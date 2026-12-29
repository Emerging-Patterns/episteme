"""What BM25 counts of a shard's text, and a question's BM25 over a run's
shards, by the compiled f2bm25 (native/bm25.cpp, which says what a word is
and how a shard's counts are laid out), with the interpreter's lock let go.
The library lies beside f2pass's, or where F2_BM25 says: it is plain C++ and
needs nothing of a card, so neither does a reader that ranks by words alone."""
import array, ctypes, os
import f2pass

LIB = ctypes.CDLL(os.environ.get("F2_BM25") or os.path.join(os.path.dirname(f2pass.__file__), "libf2bm25.so"))
LIB.f2_count.restype, LIB.f2_count.argtypes = ctypes.c_long, [ctypes.c_char_p, ctypes.c_long, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_long]
LIB.f2_word_scores.restype, LIB.f2_word_scores.argtypes = None, [ctypes.c_int, ctypes.POINTER(ctypes.c_char_p), ctypes.c_char_p, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]


def count(sh):
    """a shard's counts, as bytes: for each word the paragraphs that hold it
    and how often, and each paragraph's length in words"""
    raw = sh["text"].encode()
    spans = array.array("i", [x for a, b, _ in sh["spans"] for x in (a, b)])
    n = room = 2 * len(raw)
    while n >= room:  # they take about as many bytes as the text, and are counted again when that was not room enough
        room = n + 64
        out = ctypes.create_string_buffer(room)
        n = LIB.f2_count(raw, len(raw), len(sh["spans"]), spans.buffer_info()[0], out, room)
    return ctypes.string_at(out, n)


def scores(counts, paras, question):
    """per paragraph of the shards whose counts are given, laid end to end
    (paras in all), as doubles: what f2pass.fuse reads; and how much of the
    question each paragraph holds: which shards to read first"""
    out, held, raw = (ctypes.c_double * paras)(), (ctypes.c_double * paras)(), question.encode()
    LIB.f2_word_scores(len(counts), (ctypes.c_char_p * len(counts))(*counts), raw, len(raw), out, held)
    return out, held
