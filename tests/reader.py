#!/usr/bin/env python3
"""The F2 reader without a card, from a shard's first reading to the answer:
f2serve.py runs over its library built for the processor, with the model's
layers at their real sizes and weights drawn by a seed, so what it answers
means nothing and is the same every time. Two shards' scores have to be
those written down here, which a card gives too (F2_DEVICE=cuda), and nearly
the same with their states coded by a book. A kept state has to answer as the
reading that made it did, and without a card a question that finds shards
nobody has read has to be answered at once by their words and by one small
shard made of their likeliest paragraphs, say how many, and have them read
afterwards, by calls that give way to the next question. A question has its
answer when its time is up, whatever a pass does. And a reader that stands in
for another has to refuse and to rest while that one answers, and to use the
scores that one kept without touching their file.
usage: reader.py"""
import array, ctypes, http.server, json, os, random, socket, statistics, struct, subprocess, sys, tempfile, threading, time, urllib.error, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
MANY, QUESTION = 5, "where does the amber river meet the stone jetty?"
sys.path.insert(0, HERE + "/../deploy/f2")


def scored():
    """two shards' scores for the question, alone and beside another. On the processor a reading that gives way has to be left, and to come out the same when it is made again"""
    import f2pass, model, store
    shards = [store.Store().shard("s", i) for i in (1, 2)]
    blobs = [model.prefill(sh) for sh in shards]
    if f2pass.DEVICE == "cpu":
        busy = (ctypes.c_int * 1)(1)
        f2pass.give_way(busy)
        try:
            model.prefill(shards[0])
            sys.exit("a shard was read to its end while a question waited")
        except RuntimeError:
            busy[0] = 0
        assert bytes(model.prefill(shards[0])) == bytes(blobs[0]), "a reading made again is another"
        f2pass.give_way(until=time.monotonic() + 0.05)
        try:
            model.prefill(shards[0])
            sys.exit("a shard was read to its end though the time was up")
        except RuntimeError:
            f2pass.give_way()
    states = [model.unpack(blob) for blob in blobs]
    beside = model.tail(states, ["what is a fable?", QUESTION])
    return [[list(model.scores(st, QUESTION)) for st in states], [list(row[1]) for row in beside]]


def short():
    """what a question gets, and what the shard it finds unread gets afterwards, while the limit of the process leaves no memory for a first reading, and while it leaves enough once what can be made again is given up"""
    import f2serve as F
    shard = F.parse("== long | 0 | f2 | w\n[p1] %s\n" % ("stone and water " * 200))
    before = F.rss()["VmRSS"]
    F.model.prefill(shard)
    peak = next(int(line.split()[1]) / 1e6 for line in open("/proc/self/status") if line.startswith("VmHWM")) - before
    assert peak < 1.2 * F.takes(shard) / 1e9, "a first reading takes %.2f GB, more than f2serve.takes says" % peak
    F.limit = {"memory.high": None, "memory.max": 1e12}.get
    assert 0.99e12 < F.to_spare() < 1e12, F.to_spare()
    given_up = lambda: not F.STORE.kept and not F.LOTS and all(isinstance(run.shards, F.Again) for run in F.LEFT.values())
    answers, passes, tail = [], [], F.model.tail
    F.model.tail = lambda states, questions: passes.append(len(states)) or tail(states, questions)
    for spare in lambda: 0, lambda: 1e12 * given_up():
        F.to_spare = spare
        F.FULL.clear()
        for _ in range(2):
            answers.append(F.notice(QUESTION, [{"source": "s", "n": i} for i in range(1, MANY + 1)])[1:])
            while F.LEFT:
                time.sleep(0.05)
        assert len(answers) > 2 or max(passes) == 1, "a pass over %d shards where there is no memory for it" % max(passes)
    return answers


if len(sys.argv) > 1:  # this program again, over the store and the model it has made
    print(json.dumps({"scores": scored, "short": short}[sys.argv[1]]()))
    sys.exit()

WORK = tempfile.TemporaryDirectory()
HOME = WORK.name
os.environ.setdefault("F2_DEVICE", "cpu")
os.environ.setdefault("THREADS", str(min(4, len(os.sched_getaffinity(0)))))
os.environ.setdefault("WAIT_S", "300")  # a slow machine is no failure: only the questions whose time is meant to be up have less
os.environ.update(EPISTEME_HOME=HOME, F2_MODEL=HOME + "/model", F2_BOOK=HOME + "/book", F2_STATES=HOME + "/states", F2_SCORES=HOME + "/scores", WARM="0")
for name in ("F2_TAIL", "F2_WORDNULLS"):
    os.environ.pop(name, None)
from tokenizers import Tokenizer, models, pre_tokenizers

WORDS = "amber basil cedar delta ember fable grove haven ivory jetty knoll larch maple north olive pearl quill river stone tidal umber vivid wheat yield".split()
SCORES = [[0.153, 0.2126, 0.07859, 0.3021, 0.08228], [0.09555, 0.2837, 0.1775]]
# f2serve.SCORED, and the scores the reader keeps of the shards for the question with that number: less their nulls and over their lengths
MEANT = 1, [[-0.0103, -0.0108, -0.00645, -0.0147, -0.00752], [-0.00852, -0.0127, -0.0141], [-0.00963, -0.00746, -0.0045, -0.00977, -0.0112, -0.0109], [-0.00846, -0.0153],
            [-0.00867, -0.00803, -0.00969, -0.0129, -0.00768]]
RND = random.Random(11)
SIGNED = bytes(0x3C | i & 0x80 for i in range(256))  # a bf16's upper byte: with any lower one, 0.008 to 0.031 of either sign


def drawn(n, heads=False):
    """n numbers; heads: the second half of them four times as large, so that no head passes for the other"""
    b = bytearray(RND.randbytes(2 * n))
    b[1::2] = b[1::2].translate(SIGNED)
    if heads:
        b[n + 1::2] = bytes(x | 1 for x in b[n + 1::2])
    return bytes(b)


def model(path):
    """a safetensors file of the tensors the reader reads, and a tokenizer that takes a byte for a token"""
    tensors = {"embed_tokens.weight": [256, 1024]}
    for li in range(12):
        p = "layers.%d." % li
        tensors.update({p + "input_layernorm.weight": [1024], p + "post_attention_layernorm.weight": [1024], p + "mlp.gate_proj.weight": [3584, 1024],
                        p + "mlp.up_proj.weight": [3584, 1024], p + "mlp.down_proj.weight": [1024, 3584]})
        if li % 4 == 3:
            tensors.update({p + "self_attn." + k: v for k, v in {
                "q_proj.weight": [4096, 1024], "k_proj.weight": [512, 1024], "v_proj.weight": [512, 1024], "o_proj.weight": [1024, 2048],
                "q_norm.weight": [256], "k_norm.weight": [256]}.items()})
        else:
            tensors.update({p + "linear_attn." + k: v for k, v in {
                "in_proj_qkv.weight": [6144, 1024], "in_proj_z.weight": [2048, 1024], "in_proj_b.weight": [16, 1024], "in_proj_a.weight": [16, 1024],
                "out_proj.weight": [1024, 2048], "conv1d.weight": [6144, 1, 4], "A_log": [16], "dt_bias": [16], "norm.weight": [128]}.items()})
    head, at = {}, 0
    for name, shape in tensors.items():
        n, wide = 1, 4 if name.endswith("A_log") else 2
        for s in shape:
            n *= s
        head["model.language_model." + name] = {"dtype": "F32" if wide == 4 else "BF16", "shape": shape, "data_offsets": [at, at + n * wide]}
        at += n * wide
    said = json.dumps(head, separators=(",", ":")).encode()
    said += b" " * (-len(said) % 8)
    os.mkdir(path)
    with open(path + "/model.safetensors", "wb") as f:
        f.write(struct.pack("<Q", len(said)) + said)
        for name, t in head.items():
            n = t["data_offsets"][1] - t["data_offsets"][0]
            f.write(array.array("f", [0.1 * i for i in range(n // 4)]).tobytes() if t["dtype"] == "F32" else drawn(n // 2, name.endswith(("k_proj.weight", "v_proj.weight"))))
    letters = sorted(pre_tokenizers.ByteLevel.alphabet())
    tok = Tokenizer(models.BPE(vocab={c: i for i, c in enumerate(letters)}, merges=[]))
    tok.pre_tokenizer = pre_tokenizers.ByteLevel(add_prefix_space=False, use_regex=False)
    tok.save(path + "/tokenizer.json")


def book(path):
    """a book (names.book) of a transform that is its own inverse, a reflection of the rows, with eight bits for most of what it gives"""
    v = [RND.gauss(0, 1) for _ in range(1536)]
    size = sum(x * x for x in v)
    turned = array.array("f", [(i == j) - 2 * x * y / size for i, x in enumerate(v) for j, y in enumerate(v)]).tobytes()
    with open(path, "wb") as f:
        f.write(b"F2BOOK1\n" + struct.pack("<3i2f", 1536, 8, 4, 16.0, 8.0) + bytes(4) + bytes(1536 * 4) + turned + turned)
        f.write(bytes([8] * 1500 + [7] * 36) + array.array("f", [0.04] * 1536).tobytes())


def shards(n):
    import store
    json.dump({"shard_tokens": 40000, "chars_per_token": 100}, open(HOME + "/config.json", "w"))
    d = "%s/%s" % (store.shard_dir(), store.source_dir("s"))
    os.makedirs(d)
    for i in range(1, n + 1):
        paras = [[k + 1, 0, 0, " ".join(RND.choices(WORDS, k=RND.randint(4, 30)))] for k in range(RND.randint(2, 6))]
        rec = {"id": "r%d" % i, "ts": "2024-01-%02d" % i, "source": "s", "author": "a", "paras": paras}
        json.dump({"n": i, "items": [{"rec": rec, "from": 1, "upto": len(paras)}]}, open("%s/%08d.json" % (d, i), "w"))


class Reader:
    """f2serve.py on a port of its own"""

    def __init__(self, **env):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            self.port = s.getsockname()[1]
        self.log = open(HOME + "/log", "w+")
        self.of = subprocess.Popen([sys.executable, HERE + "/../deploy/f2/f2serve.py"], env=dict(os.environ, PORT=str(self.port), **env), stdout=self.log, stderr=self.log)
        self.path = env.get("F2_FIRST") and "/stats" or "/health"  # what answers as soon as it has started

    def __enter__(self):
        for _ in range(1200):
            try:
                self.asked(self.path)
                return self
            except OSError:
                assert self.of.poll() is None, self.said()
                time.sleep(0.1)
        raise AssertionError("the reader did not start: " + self.said())

    def __exit__(self, *_):
        self.of.terminate()
        self.of.wait()

    def said(self):
        self.log.seek(0)
        return self.log.read()

    def asked(self, path, body=None):
        req = urllib.request.Request("http://127.0.0.1:%d%s" % (self.port, path), json.dumps(body).encode() if body else None)
        with urllib.request.urlopen(req, timeout=300) as r:
            return json.load(r)

    def run(self, question):
        return self.asked("/v1/episteme/run", {"question": question, "shards": [{"source": "s", "n": i} for i in range(1, MANY + 1)]})

    def refuses(self):
        """whether it answers neither its health nor a question"""
        no = 0
        for ask in lambda: self.asked("/health"), lambda: self.run(QUESTION):
            try:
                ask()
            except urllib.error.HTTPError as e:
                assert e.code == 503, e
                no += 1
        assert no != 1, "it refuses one of the two"
        return no == 2

    def whole(self):
        """the answer once what the question left is read"""
        for _ in range(3000):
            if not self.asked("/stats")["left"]:
                return self.run(QUESTION)
            time.sleep(0.1)
        raise AssertionError("what was left is not read: " + self.said())


model(HOME + "/model")
shards(MANY)
book(HOME + "/book")
os.mkdir(HOME + "/states")


def near(what, a, b, by):
    for one, two in zip(a, b):
        assert len(one) == len(two) and all(abs(x - y) <= by * max(abs(x), abs(y)) for x, y in zip(one, two)), "%s: %s, not %s" % (what, a, b)


for coded, by in ("/no/book", 0.02), (HOME + "/book", 0.05):
    alone, beside = json.loads(subprocess.run([sys.executable, __file__, "scores"], env=dict(os.environ, F2_BOOK=coded), stdout=subprocess.PIPE, check=True).stdout)
    near("raise SCORED in f2serve.py if a score is to be made in another way: two shards' scores", alone, SCORES, by)
    near("a question's scores beside another's", beside, alone, 0.02)

with Reader(WAIT_S="0") as r:  # a question that waits for every shard, each read for the first time
    first = r.run(QUESTION)
    assert first["states"] == {"prefill": MANY} and first["ranked"], first
SCORED = HOME + "/scores" + (".cpu" if os.environ["F2_DEVICE"] == "cpu" else "")


def wrote():
    """what the reader kept when it was stopped (f2serve.keep): what it said, and the scores end to end"""
    raw = open(SCORED, "rb").read()
    n = struct.unpack_from("<Q", raw, 8)[0]
    return json.loads(raw[16:16 + n]), array.array("f", raw[16 + n:])


import names, store

said, flat = wrote()
of = {k: [flat.pop(0) for _ in range(n)] for (k, _, _), n in zip(said["keys"], said["lens"])}
now = said["by"][0][-1], [[float("%.3g" % x) for x in of[names.key(store.Store().shard("s", i)["text"])]] for i in range(1, MANY + 1)]
before, after = ([x for row in rows for x in row] for _, rows in (MEANT, now))
moved = len(before) != len(after) or max(abs(x - y) for x, y in zip(before, after)) > 0.1 * statistics.pstdev(before)
assert not moved or now[0] != MEANT[0], "a score is made in another way than the scores kept as SCORED %d were: raise SCORED in f2serve.py" % now[0]
assert not moved and now[0] == MEANT[0], "with SCORED raised, MEANT is now %s, %s" % now
os.remove(SCORED)
kept = sorted(f for f in os.listdir(HOME + "/states") if not f.endswith(".wn.f2"))
assert len(kept) == MANY, kept
with Reader(WAIT_S="0") as r:
    again = r.run(QUESTION)
    assert again["states"] == {"disk": MANY} and again["reads"] == first["reads"], "a kept state answers otherwise than the reading that made it: %s" % again["states"]
os.remove(SCORED)
for f in kept[:2]:
    os.remove(HOME + "/states/" + f)
with Reader() as r:
    late = r.run(QUESTION)
    if os.environ["F2_DEVICE"] == "cuda":  # a card reads a shard in a second: the question has it read
        assert late["states"] == {"disk": MANY - 2, "prefill": 2}, late
        sys.exit(print("reader: ok, on a card"))
    assert late["states"] == {"disk": MANY - 2, "late": 2, "made": 2} and "2 of the run's %d shards" % MANY in late["note"], "a question waited for shards nobody had read: %s" % late
    whole = r.whole()
    assert whole["states"] == {"kept": MANY} and "note" not in whole, "the shards left were not read afterwards: %s" % whole
    assert whole["reads"] == first["reads"], "the whole answer is another one than when nothing was left"
assert len([f for f in os.listdir(HOME + "/states") if not f.endswith(".wn.f2")]) == MANY, "the state of a shard made for a question was kept"

# a shard made of all that is in the one nobody has read is that shard, and has to answer as it (less the same null: "N/A")
os.remove(SCORED)
with Reader(WORDNULLS="0") as r:
    plain = r.run(QUESTION)
    assert plain["states"] == {"disk": MANY}, plain
os.remove(SCORED)
os.remove(HOME + "/states/" + kept[0])
with Reader(WORDNULLS="0") as r:
    made = r.run(QUESTION)
    assert made["states"] == {"disk": MANY - 1, "late": 1, "made": 1}, made
    assert made["reads"] == plain["reads"], "a shard made for the question answers otherwise than the one it is made of"
    r.whole()

os.remove(SCORED)
os.remove(HOME + "/states/" + kept[0])
told = subprocess.run([sys.executable, __file__, "short"], env=os.environ, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
assert not told.returncode, told.stderr
none, again, some, whole = json.loads(told.stdout)
assert none[0] == {"disk": MANY - 1, "late": 1} and again[0] == {"kept": MANY - 1, "words": 1}, "a shard there is no memory for is read, or promised: %s, %s" % (none[0], again[0])
assert told.stderr.count("no room for a shard") == 1, told.stderr
assert some[0] == {"kept": MANY - 1, "late": 1, "made": 1} and whole == [{"kept": MANY}, first["reads"]], "what can be made again is not given up for a first reading: %s, %s" % (some[0], whole)

with Reader(WAIT_S="0.2") as r:  # its time is up in the midst of a pass, or before the first
    t = time.monotonic()
    late = r.run(QUESTION)
    assert time.monotonic() - t < 5 and sum(late["states"].values()) == MANY, late
    assert r.whole()["reads"] == first["reads"], "the whole answer is another one after a pass was left"


class First(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.end_headers()

    def log_message(self, *_):
        pass


def first_up(port=0):
    """a server in the place of the reader that has a card, which answers its health and nothing else"""
    up = http.server.ThreadingHTTPServer(("127.0.0.1", port), First)
    threading.Thread(target=up.serve_forever, daemon=True).start()
    return up


# the scores that a reader on a card kept, of another version: this one's own with the shards' paragraphs the other way round
def scores(said, flat):
    """a file of kept scores (f2serve.keep)"""
    head = json.dumps(said).encode()
    return b"F2SCORE1" + struct.pack("<Q", len(head)) + head + flat.tobytes()


(said, flat), turned = wrote(), array.array("f")
for lens in said["lens"]:
    turned.extend(reversed(flat[len(turned):len(turned) + lens]))
with open(SCORED, "wb") as f:  # its own are of another question: the shards whose states it reads back into memory
    f.write(scores(dict(said, keys=[[k, "what is a fable?", many] for k, _, many in said["keys"]]), flat))
said["by"][1:] = "another version", "a card"
os.remove(names.state(said["keys"][0][0]))
said["keys"], said["lens"], turned = said["keys"][1:], said["lens"][1:], turned[said["lens"][0]:]  # but for one shard, which nobody has read
card = scores(said, turned)
with open(HOME + "/scores", "wb") as f:
    f.write(card)
up = first_up()
with Reader(F2_FIRST="http://127.0.0.1:%d/" % up.server_port, RAM_GB="1", WARM="1") as r:
    assert r.refuses(), "it answers beside the reader it stands in for"
    time.sleep(1)
    assert r.asked("/stats")["ram_states"] == 0, "it reads states beside the reader it stands in for"
    up.shutdown()
    up.server_close()
    theirs = r.run(QUESTION)
    assert theirs["states"] == {"kept": MANY - 1, "late": 1, "made": 1} and theirs["reads"] != first["reads"], "the scores the other reader kept are not used: %s" % theirs
    up = first_up(up.server_port)
    assert r.refuses(), "it goes on beside the reader it stands in for"
    up.shutdown()
    up.server_close()
    assert not r.refuses() and r.whole()["states"] == {"kept": MANY}
    for _ in range(300):
        if r.asked("/stats")["ram_states"]:
            break
        time.sleep(0.1)
    assert r.asked("/stats")["ram_states"], "nothing is read back once the other reader is gone"
assert open(HOME + "/scores", "rb").read() == card, "the other reader's scores were written over"
with open(SCORED, "rb") as f:
    assert f.read().count(QUESTION.encode()) == 1, "the other reader's scores are kept as its own"
print("reader: ok")
