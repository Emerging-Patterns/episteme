# proofs of laws/NamedSourcesNeedNoListing.bend
import Base
import ../src/shard.bend as S
import ../src/filter.bend as F
import ../laws/NamedSourcesNeedNoListing.bend as Laws
import ../laws/SourceDirsAreSafeAndDistinct.bend as L1
import ../laws/defs/Specification.bend as D1
import ./InputIsComparedByNotes.bend as P1
import ./ShardSourcesSorted.bend as P2
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/OffsetsHeld.bend as M4
import ./lemmas/PackingSteps.bend as M2
import ./lemmas/TextOrder.bend as M3

# --- a name reads back only as the source whose directory it is ---

# whatever source name reads back as, name is its directory
def backs(name: String) -> Type:
  @r: String -> {S.Shard.undir.go(name, S.Plain{}) == Some{r} : Maybe<&2, String>}
    -> {S.Shard.dir(r) == name : String}

# an escape and the name after it are the directory of its code point and of
# the source after it
def escaped(
  a: Bool,
  b: Bool,
  c: Bool,
  +h: Char,
  +l: Char,
  +u: String,
  +src: String,
  ea: {String.eq(SCon{h, SCon{l, SNil{}}}, "25") == a : Bool},
  eb: {String.eq(SCon{h, SCon{l, SNil{}}}, "2F") == b : Bool},
  ec: {String.eq(SCon{h, SCon{l, SNil{}}}, "2E") == c : Bool},
  +got: Maybe<&2, String>,
  eg: {S.Shard.undir.go(u, S.Plain{}) == got : Maybe<&2, String>},
  e: {S.Shard.undir.cons(S.Shard.code.of(a, b, c), got) == Some{src} : Maybe<&2, String>},
  ih: backs(u)
) -> {S.Shard.dir(src) == SCon{'%', SCon{h, SCon{l, u}}} : String}:
  match a b c got:
    case True{} _ _ None{}:
      Empty.absurd({S.Shard.dir(src) == SCon{'%', SCon{h, SCon{l, u}}} : String}, P1.none_some(String, src, e))
    case True{} _ _ Some{+r}:
      %P1.some_eq(String, SCon{'%', r}, src, e)
        : {S.Shard.dir(_) == SCon{'%', SCon{h, SCon{l, u}}} : String}
      %Equal.sym(String, S.Shard.dir(r), u, ih(r, eg))
        : {"%25" ++ _ == SCon{'%', SCon{h, SCon{l, u}}} : String}
      Equal.cong(String, String, t => SCon{'%', t ++ u}, "25", SCon{h, SCon{l, SNil{}}},
        Equal.sym(String, SCon{h, SCon{l, SNil{}}}, "25",
          M3.eq_true(SCon{h, SCon{l, SNil{}}}, "25", ea)))
    case False{} True{} _ None{}:
      Empty.absurd({S.Shard.dir(src) == SCon{'%', SCon{h, SCon{l, u}}} : String}, P1.none_some(String, src, e))
    case False{} True{} _ Some{+r}:
      %P1.some_eq(String, SCon{'/', r}, src, e)
        : {S.Shard.dir(_) == SCon{'%', SCon{h, SCon{l, u}}} : String}
      %Equal.sym(String, S.Shard.dir(r), u, ih(r, eg))
        : {"%2F" ++ _ == SCon{'%', SCon{h, SCon{l, u}}} : String}
      Equal.cong(String, String, t => SCon{'%', t ++ u}, "2F", SCon{h, SCon{l, SNil{}}},
        Equal.sym(String, SCon{h, SCon{l, SNil{}}}, "2F",
          M3.eq_true(SCon{h, SCon{l, SNil{}}}, "2F", eb)))
    case False{} False{} True{} None{}:
      Empty.absurd({S.Shard.dir(src) == SCon{'%', SCon{h, SCon{l, u}}} : String}, P1.none_some(String, src, e))
    case False{} False{} True{} Some{+r}:
      %P1.some_eq(String, SCon{'.', r}, src, e)
        : {S.Shard.dir(_) == SCon{'%', SCon{h, SCon{l, u}}} : String}
      %Equal.sym(String, S.Shard.dir(r), u, ih(r, eg))
        : {"%2E" ++ _ == SCon{'%', SCon{h, SCon{l, u}}} : String}
      Equal.cong(String, String, t => SCon{'%', t ++ u}, "2E", SCon{h, SCon{l, SNil{}}},
        Equal.sym(String, SCon{h, SCon{l, SNil{}}}, "2E",
          M3.eq_true(SCon{h, SCon{l, SNil{}}}, "2E", ec)))
    case False{} False{} False{} _:
      Empty.absurd({S.Shard.dir(src) == SCon{'%', SCon{h, SCon{l, u}}} : String}, P1.none_some(String, src, e))

# a plain code point and the name after it are the directory of it and of
# the source after it; one that is / or . is no directory's
def plained(
  sl: Bool,
  d: Bool,
  +c: Char,
  +rest: String,
  +src: String,
  ep: {S.Shard.is(c, "%") == False{} : Bool},
  es: {S.Shard.is(c, "/") == sl : Bool},
  ed: {S.Shard.is(c, ".") == d : Bool},
  +got: Maybe<&2, String>,
  eg: {S.Shard.undir.go(rest, S.Plain{}) == got : Maybe<&2, String>},
  e: {S.Shard.undir.plain(False{}, Bool.or(sl, d), c, got) == Some{src} : Maybe<&2, String>},
  ih: backs(rest)
) -> {S.Shard.dir(src) == SCon{c, rest} : String}:
  match sl d got:
    case True{} _ _:
      Empty.absurd({S.Shard.dir(src) == SCon{c, rest} : String}, P1.none_some(String, src, e))
    case False{} True{} _:
      Empty.absurd({S.Shard.dir(src) == SCon{c, rest} : String}, P1.none_some(String, src, e))
    case False{} False{} None{}:
      Empty.absurd({S.Shard.dir(src) == SCon{c, rest} : String}, P1.none_some(String, src, e))
    case False{} False{} Some{+r}:
      %P1.some_eq(String, SCon{c, r}, src, e)
        : {S.Shard.dir(_) == SCon{c, rest} : String}
      %Equal.sym(Bool, S.Shard.is(c, "%"), False{}, ep)
        : {S.Shard.dir.ch(_, S.Shard.is(c, "/"), S.Shard.is(c, "."), c, S.Shard.dir(r)) == SCon{c, rest} : String}
      %Equal.sym(Bool, S.Shard.is(c, "/"), False{}, es)
        : {S.Shard.dir.ch(False{}, _, S.Shard.is(c, "."), c, S.Shard.dir(r)) == SCon{c, rest} : String}
      %Equal.sym(Bool, S.Shard.is(c, "."), False{}, ed)
        : {S.Shard.dir.ch(False{}, False{}, _, c, S.Shard.dir(r)) == SCon{c, rest} : String}
      Equal.cong(String, String, t => SCon{c, t}, S.Shard.dir(r), rest, ih(r, eg))

# what c and the name after it read back as, by whether c is a %
def read_on(+p: Bool, +c: Char, rest: String) -> Maybe<&2, String>:
  S.Shard.undir.plain(p, Bool.or(S.Shard.is(c, "/"), S.Shard.is(c, ".")), c,
    S.Shard.undir.go(rest, Bool.pick(S.Pend, p, S.Pct{}, S.Plain{})))

# a name read back as src after a % is, with it, src's directory
def after_pct(+rest: String, +src: String) -> Type:
  {S.Shard.undir.go(rest, S.Pct{}) == Some{src} : Maybe<&2, String>}
    -> {S.Shard.dir(src) == SCon{'%', rest} : String}

# a name that begins with c is the directory of the source it reads back as,
# by whether c is a %, when the name after c is and, after a %, the escape is
def headed(
  p: Bool,
  +c: Char,
  +rest: String,
  +src: String,
  ep: {S.Shard.is(c, "%") == p : Bool},
  e: {read_on(p, c, rest) == Some{src} : Maybe<&2, String>},
  ih: backs(rest),
  esc: after_pct(rest, src)
) -> {S.Shard.dir(src) == SCon{c, rest} : String}:
  match p:
    case True{}:
      %Equal.sym(Char, c, '%', M3.chr_eq(c, '%', ep)) : {S.Shard.dir(src) == SCon{_, rest} : String}
      esc(e)
    case False{}:
      plained(S.Shard.is(c, "/"), S.Shard.is(c, "."), c, rest, src, ep, {==}, {==},
        S.Shard.undir.go(rest, S.Plain{}), {==}, e, ih)

# a name that reads back as a source is that source's directory
law dir_back:
  for name: String
  for +src: String
  for e: {S.Shard.undir.go(name, S.Plain{}) == Some{src} : Maybe<&2, String>}
  {S.Shard.dir(src) == name : String}

def dir_back(name, src, e):
  match name:
    case SNil{}:
      %P1.some_eq(String, "", src, e) : {S.Shard.dir(_) == "" : String}
      {==}
    case SCon{+c, SNil{}}:
      headed(S.Shard.is(c, "%"), c, "", src, {==}, e, r => q => dir_back("", r, q),
        q => Empty.absurd({S.Shard.dir(src) == "%" : String}, P1.none_some(String, src, q)))
    case SCon{+c, SCon{+h, SNil{}}}:
      headed(S.Shard.is(c, "%"), c, SCon{h, SNil{}}, src, {==}, e, r => q => dir_back(SCon{h, SNil{}}, r, q),
        q => Empty.absurd({S.Shard.dir(src) == SCon{'%', SCon{h, SNil{}}} : String}, P1.none_some(String, src, q)))
    case SCon{+c, SCon{+h, SCon{+l, +u}}}:
      headed(S.Shard.is(c, "%"), c, SCon{h, SCon{l, u}}, src, {==}, e,
        r => q => dir_back(SCon{h, SCon{l, u}}, r, q),
        q => escaped(String.eq(SCon{h, SCon{l, SNil{}}}, "25"), String.eq(SCon{h, SCon{l, SNil{}}}, "2F"),
          String.eq(SCon{h, SCon{l, SNil{}}}, "2E"), h, l, u, src, {==}, {==}, {==},
          S.Shard.undir.go(u, S.Plain{}), {==}, q, r => w => dir_back(u, r, w)))

# --- the directories a filter names ---

# a name that is no source's is not text's directory
def no_dir(
  b: Bool,
  +name: String,
  +text: String,
  eb: {String.eq(name, S.Shard.dir(text)) == b : Bool},
  eg: {S.Shard.undir(name) == None{} : Maybe<&2, String>}
) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, P1.none_some(String, text,
        Equal.trans(Maybe<&2, String>, None{}, S.Shard.undir(name), Some{text},
          Equal.sym(Maybe<&2, String>, S.Shard.undir(name), None{}, eg),
          (%Equal.sym(String, name, S.Shard.dir(text), M3.eq_true(name, S.Shard.dir(text), eb))
            : {S.Shard.undir(_) == Some{text} : Maybe<&2, String>}
          L1.dir_round(text)))))

# src's directory is text's exactly when src is text
def same_dir(
  b: Bool,
  c: Bool,
  +name: String,
  +text: String,
  +src: String,
  eb: {String.eq(name, S.Shard.dir(text)) == b : Bool},
  ec: {String.eq(src, text) == c : Bool},
  eg: {S.Shard.undir(name) == Some{src} : Maybe<&2, String>}
) -> {b == c : Bool}:
  match b c:
    case False{} False{}:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      Equal.trans(Bool, True{}, String.eq(src, text), False{},
        (%P1.some_eq(String, src, text,
          Equal.trans(Maybe<&2, String>, Some{src}, S.Shard.undir(name), Some{text},
            Equal.sym(Maybe<&2, String>, S.Shard.undir(name), Some{src}, eg),
            (%Equal.sym(String, name, S.Shard.dir(text), M3.eq_true(name, S.Shard.dir(text), eb))
              : {S.Shard.undir(_) == Some{text} : Maybe<&2, String>}
            L1.dir_round(text))))
          : {True{} == String.eq(src, _) : Bool}
        Equal.sym(Bool, String.eq(src, src), True{}, M2.eq_refl(src))), ec)
    case False{} True{}:
      Equal.trans(Bool, False{}, String.eq(name, S.Shard.dir(text)), True{},
        Equal.sym(Bool, String.eq(name, S.Shard.dir(text)), False{}, eb),
        (%M3.eq_true(src, text, ec) : {String.eq(name, S.Shard.dir(_)) == True{} : Bool}
        %Equal.sym(String, S.Shard.dir(src), name, dir_back(name, src, eg)) : {String.eq(name, _) == True{} : Bool}
        M2.eq_refl(name)))

# a name is text's directory or one the others' selectors let through exactly
# when all of them let it through
def one_more(
  got: Maybe<&2, String>,
  +name: String,
  +text: String,
  +rest: List<&2, F.Sel>,
  eg: {S.Shard.undir(name) == got : Maybe<&2, String>}
) -> {Bool.or(String.eq(name, S.Shard.dir(text)), F.Filter.reads.of(rest, got))
    == F.Filter.reads.of(F.Exact{text} <> rest, got)
    : Bool}:
  match got:
    case None{}:
      %Equal.sym(Bool, String.eq(name, S.Shard.dir(text)), False{},
        no_dir(String.eq(name, S.Shard.dir(text)), name, text, {==}, eg))
        : {Bool.or(_, False{}) == False{} : Bool}
      {==}
    case Some{+src}:
      %Equal.sym(Bool, String.eq(name, S.Shard.dir(text)), String.eq(src, text),
        same_dir(String.eq(name, S.Shard.dir(text)), String.eq(src, text), name, text, src, {==}, {==}, eg))
        : {Bool.or(_, F.Filter.picks(rest, src))
          == List.any.if(_u => F.Filter.picks(rest, src), String.eq(src, text)) : Bool}
      Equal.sym(Bool, List.any.if(_u => F.Filter.picks(rest, src), String.eq(src, text)),
        Bool.or(String.eq(src, text), F.Filter.picks(rest, src)),
        M4.any_if_or(String.eq(src, text), F.Filter.picks(rest, src), F.Filter.picks(rest, src), {==}))

# no selector lets no name through
def none_read(got: Maybe<&2, String>) -> {False{} == F.Filter.reads.of([], got) : Bool}:
  match got:
    case None{}:
      {==}
    case Some{_src}:
      {==}

# laws/NamedSourcesNeedNoListing.bend's dirs_read of sels and name
def said_read(+sels: List<&2, F.Sel>, +name: String) -> Type:
  @ns: List<&2, String> -> {F.Filter.dirs(sels) == Some{ns} : Maybe<&2, List<&2, String>>}
    -> {D1.mem(name, ns) == F.Filter.reads(sels, name) : Bool}

# what one more selector names, beside what the others do
def put_read(
  sel: F.Sel,
  +rest: List<&2, F.Sel>,
  more: Maybe<&2, List<&2, String>>,
  +ds: List<&2, String>,
  +name: String,
  em: {F.Filter.dirs(rest) == more : Maybe<&2, List<&2, String>>},
  e: {F.Filter.dirs.put(sel, more) == Some{ds} : Maybe<&2, List<&2, String>>},
  ih: said_read(rest, name)
) -> {D1.mem(name, ds) == F.Filter.reads(sel <> rest, name) : Bool}:
  match sel more:
    case F.Exact{+text} Some{+ns}:
      %P1.some_eq(List<&2, String>, S.Shard.insert(ns, S.Shard.dir(text)), ds, e)
        : {D1.mem(name, _) == F.Filter.reads(F.Exact{text} <> rest, name) : Bool}
      %Equal.sym(Bool, D1.mem(name, S.Shard.insert(ns, S.Shard.dir(text))),
        Bool.or(String.eq(name, S.Shard.dir(text)), D1.mem(name, ns)),
        M3.mem_insert(ns, name, S.Shard.dir(text)))
        : {_ == F.Filter.reads(F.Exact{text} <> rest, name) : Bool}
      %Equal.sym(Bool, D1.mem(name, ns), F.Filter.reads(rest, name), ih(ns, em))
        : {Bool.or(String.eq(name, S.Shard.dir(text)), _) == F.Filter.reads(F.Exact{text} <> rest, name) : Bool}
      one_more(S.Shard.undir(name), name, text, rest, {==})
    case F.Exact{+text} None{}:
      Empty.absurd({D1.mem(name, ds) == F.Filter.reads(F.Exact{text} <> rest, name) : Bool},
        P1.none_some(List<&2, String>, ds, e))
    case F.Prefix{+text} _:
      Empty.absurd({D1.mem(name, ds) == F.Filter.reads(F.Prefix{text} <> rest, name) : Bool},
        P1.none_some(List<&2, String>, ds, e))

def Laws.dirs_read(sels, ds, e, name):
  match sels:
    case Nil{}:
      %P1.some_eq(List<&2, String>, [], ds, e) : {D1.mem(name, _) == F.Filter.reads([], name) : Bool}
      none_read(S.Shard.undir(name))
    case Con{+sel, +rest}:
      put_read(sel, rest, F.Filter.dirs(rest), ds, name, {==}, e, ns => q => Laws.dirs_read(rest, ns, q, name))

# laws/NamedSourcesNeedNoListing.bend's dirs_ascending of sels
def said_asc(sels: List<&2, F.Sel>) -> Type:
  @ns: List<&2, String> -> {F.Filter.dirs(sels) == Some{ns} : Maybe<&2, List<&2, String>>}
    -> {D1.ascending(ns) == True{} : Bool}

# one more selector's directory at its place
def put_asc(
  sel: F.Sel,
  -rest: List<&2, F.Sel>,
  more: Maybe<&2, List<&2, String>>,
  +ds: List<&2, String>,
  em: {F.Filter.dirs(rest) == more : Maybe<&2, List<&2, String>>},
  e: {F.Filter.dirs.put(sel, more) == Some{ds} : Maybe<&2, List<&2, String>>},
  ih: said_asc(rest)
) -> {D1.ascending(ds) == True{} : Bool}:
  match sel more:
    case F.Exact{+text} Some{+ns}:
      %P1.some_eq(List<&2, String>, S.Shard.insert(ns, S.Shard.dir(text)), ds, e)
        : {D1.ascending(_) == True{} : Bool}
      P2.asc_insert(ns, S.Shard.dir(text), ih(ns, em))
    case F.Exact{_text} None{}:
      Empty.absurd({D1.ascending(ds) == True{} : Bool}, P1.none_some(List<&2, String>, ds, e))
    case F.Prefix{_text} _:
      Empty.absurd({D1.ascending(ds) == True{} : Bool}, P1.none_some(List<&2, String>, ds, e))

def Laws.dirs_ascending(sels, ds, e):
  match sels:
    case Nil{}:
      %P1.some_eq(List<&2, String>, [], ds, e) : {D1.ascending(_) == True{} : Bool}
      {==}
    case Con{+sel, +rest}:
      put_asc(sel, rest, F.Filter.dirs(rest), ds, {==}, e, ns => q => Laws.dirs_ascending(rest, ns, q))

def Laws.dirs_example(_u):
  {==}
