# proofs of laws/IngestKeepsRecordsThatFit.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/shard.bend as S
import ../laws/IngestKeepsRecordsThatFit.bend as Laws
import ../laws/defs/ListMembership.bend as D1
import ../laws/defs/Specification.bend as D2
import ../laws/defs/FileNames.bend as D3
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/TextOrder.bend as M2

# a comparison of two texts of one code point is that of the two
def eq_one(b: Bool) -> {String.eq.go(SNil{}, SNil{}, b) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a code point is the one of a text of one when their numbers are equal
def is_code(c: Char, +k: U32) -> {S.Shard.is(c, SCon{Chr{k}, SNil{}}) == U32.is_eq(Char.to_u32(c), k) : Bool}:
  match c:
    case Chr{x}:
      eq_one(U32.is_eq(x, k))

# a code point's octets, three when it is one of the escaped, are those of
# the name it gets, ahead of the rest's
def octets_ch(
  p: Bool,
  sl: Bool,
  d: Bool,
  -c: Char,
  -r: String
) -> {Nat.add(Bool.pick(Nat, Bool.or(p, Bool.or(sl, d)), 3n, R.Record.wide(Char.to_u32(c))), D3.octets(r))
  == D3.octets(S.Shard.dir.ch(p, sl, d, c, r)) : Nat}:
  match p sl d:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# the octets counted for a source are its directory name's
def octets_dir(+src: String) -> {R.Record.dir.octets(src) == D3.octets(S.Shard.dir(src)) : Nat}:
  match src:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      %Equal.sym(Nat, R.Record.dir.octets(rest), D3.octets(S.Shard.dir(rest)), octets_dir(rest))
        : {Nat.add(R.Record.dir.ch(Char.to_u32(c)), _) == D3.octets(S.Shard.dir(SCon{c, rest})) : Nat}
      %is_code(c, 37) : {Nat.add(Bool.pick(Nat, Bool.or(_, Bool.or(U32.is_eq(Char.to_u32(c), 47),
        U32.is_eq(Char.to_u32(c), 46))), 3n, R.Record.wide(Char.to_u32(c))), D3.octets(S.Shard.dir(rest)))
        == D3.octets(S.Shard.dir(SCon{c, rest})) : Nat}
      %is_code(c, 47) : {Nat.add(Bool.pick(Nat, Bool.or(S.Shard.is(c, "%"), Bool.or(_,
        U32.is_eq(Char.to_u32(c), 46))), 3n, R.Record.wide(Char.to_u32(c))), D3.octets(S.Shard.dir(rest)))
        == D3.octets(S.Shard.dir(SCon{c, rest})) : Nat}
      %is_code(c, 46) : {Nat.add(Bool.pick(Nat, Bool.or(S.Shard.is(c, "%"), Bool.or(S.Shard.is(c, "/"),
        _)), 3n, R.Record.wide(Char.to_u32(c))), D3.octets(S.Shard.dir(rest)))
        == D3.octets(S.Shard.dir(SCon{c, rest})) : Nat}
      octets_ch(S.Shard.is(c, "%"), S.Shard.is(c, "/"), S.Shard.is(c, "."), c, S.Shard.dir(rest))

# a code point is NUL, or not, as the name it gets holds one
def nul_ch(
  p: Bool,
  sl: Bool,
  d: Bool,
  +c: Char,
  -r: String,
  ep: {S.Shard.is(c, "%") == p : Bool},
  es: {S.Shard.is(c, "/") == sl : Bool},
  ed: {S.Shard.is(c, ".") == d : Bool}
) -> {Bool.and(U32.is_ne(Char.to_u32(c), 0), D3.no_nul(r)) == D3.no_nul(S.Shard.dir.ch(p, sl, d, c, r)) : Bool}:
  match p sl d:
    case True{} _ _:
      %Equal.sym(Char, c, '%', M2.chr_eq(c, '%', ep))
        : {Bool.and(U32.is_ne(Char.to_u32(_), 0), D3.no_nul(r)) == D3.no_nul(r) : Bool}
      {==}
    case False{} True{} _:
      %Equal.sym(Char, c, '/', M2.chr_eq(c, '/', es))
        : {Bool.and(U32.is_ne(Char.to_u32(_), 0), D3.no_nul(r)) == D3.no_nul(r) : Bool}
      {==}
    case False{} False{} True{}:
      %Equal.sym(Char, c, '.', M2.chr_eq(c, '.', ed))
        : {Bool.and(U32.is_ne(Char.to_u32(_), 0), D3.no_nul(r)) == D3.no_nul(r) : Bool}
      {==}
    case False{} False{} False{}:
      {==}

# a source holds a NUL when its directory name does, and only then
def nul_dir(+src: String) -> {R.Record.no_nul(src) == D3.no_nul(S.Shard.dir(src)) : Bool}:
  match src:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      Equal.trans(Bool, R.Record.no_nul(SCon{c, rest}),
        Bool.and(U32.is_ne(Char.to_u32(c), 0), D3.no_nul(S.Shard.dir(rest))),
        D3.no_nul(S.Shard.dir(SCon{c, rest})),
        Equal.cong(Bool, Bool, b => Bool.and(U32.is_ne(Char.to_u32(c), 0), b),
          R.Record.no_nul(rest), D3.no_nul(S.Shard.dir(rest)), nul_dir(rest)),
        nul_ch(S.Shard.is(c, "%"), S.Shard.is(c, "/"), S.Shard.is(c, "."), c, S.Shard.dir(rest),
          {==}, {==}, {==}))

# a source can have a directory exactly when its name is one a file system
# takes
def placed_named(+src: String) -> {R.Record.placed(src) == D3.named(S.Shard.dir(src)) : Bool}:
  %nul_dir(src) : {R.Record.placed(src) == Bool.and(_, Nat.is_le(D3.octets(S.Shard.dir(src)), 255n)) : Bool}
  %octets_dir(src) : {R.Record.placed(src) == Bool.and(R.Record.no_nul(src), Nat.is_le(_, 255n)) : Bool}
  {==}

# Record.fits by its parts
def fits_parts(
  rec: R.Record
) -> {R.Record.fits(rec) == Bool.and(Laws.nonempty(D2.rec.id(rec)),
  Bool.and(Laws.nonempty(D2.rec.ts(rec)), Bool.and(Laws.nonempty(D2.rec.source(rec)),
    Bool.and(Nat.is_le(D2.rec.head(rec), U32.to_nat(P.Para.max())),
      R.Record.placed(D2.rec.source(rec)))))) : Bool}:
  match rec:
    case R.Record{id, ts, source, _author, _thread, _parent, _paras, _ptr}:
      match id:
        case SNil{}:
          {==}
        case SCon{_a, _b}:
          match ts:
            case SNil{}:
              {==}
            case SCon{_c, _d}:
              match source:
                case SNil{}:
                  {==}
                case SCon{_e, _f}:
                  {==}

def Laws.fits_spec(rec):
  %placed_named(D2.rec.source(rec)) : {R.Record.fits(rec) == Bool.and(Laws.nonempty(D2.rec.id(rec)),
    Bool.and(Laws.nonempty(D2.rec.ts(rec)), Bool.and(Laws.nonempty(D2.rec.source(rec)),
      Bool.and(Nat.is_le(D2.rec.head(rec), U32.to_nat(P.Para.max())), _)))) : Bool}
  fits_parts(rec)

# a kept record of one step is the step's record or one of the rest
def fit_from.step(
  b: Bool,
  -x: R.Record,
  -kept: List<&2, R.Record>,
  -xs: List<&2, R.Record>,
  -r: R.Record,
  h: D1.Elem(R.Record, r, R.Record.fitting.put(b, x, kept)),
  ih: D1.Elem(R.Record, r, kept) -> D1.Elem(R.Record, r, xs)
) -> D1.Elem(R.Record, r, x <> xs):
  match b:
    case True{}:
      match h:
        case Inl{e}:
          Inl{e}
        case Inr{hr}:
          Inr{ih(hr)}
    case False{}:
      Inr{ih(h)}

# every record fitting keeps is one it was given
def fit_from(
  xs: List<&2, R.Record>,
  -r: R.Record,
  h: D1.Elem(R.Record, r, R.Record.fitting(xs))
) -> D1.Elem(R.Record, r, xs):
  match xs:
    case Nil{}:
      Empty.absurd(D1.Elem(R.Record, r, []), h)
    case Con{+x, rest}:
      fit_from.step(R.Record.fits(x), x, R.Record.fitting(rest), rest, r, h,
        hr => fit_from(rest, r, hr))

def Laws.fitting_from(xs, r, h):
  fit_from(xs, r, h)

# a kept record of one step fits: it is the step's record, which fits, or
# one the rest kept
def fit_fits.step(
  b: Bool,
  -x: R.Record,
  -kept: List<&2, R.Record>,
  -r: R.Record,
  eb: {R.Record.fits(x) == b : Bool},
  h: D1.Elem(R.Record, r, R.Record.fitting.put(b, x, kept)),
  ih: D1.Elem(R.Record, r, kept) -> {R.Record.fits(r) == True{} : Bool}
) -> {R.Record.fits(r) == True{} : Bool}:
  match b:
    case True{}:
      match h:
        case Inl{e}:
          %Equal.sym(R.Record, r, x, e) : {R.Record.fits(_) == True{} : Bool}
          eb
        case Inr{hr}:
          ih(hr)
    case False{}:
      ih(h)

# every record fitting keeps fits
def fit_fits(
  xs: List<&2, R.Record>,
  -r: R.Record,
  h: D1.Elem(R.Record, r, R.Record.fitting(xs))
) -> {R.Record.fits(r) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({R.Record.fits(r) == True{} : Bool}, h)
    case Con{+x, rest}:
      fit_fits.step(R.Record.fits(x), x, R.Record.fitting(rest), r, {==}, h,
        hr => fit_fits(rest, r, hr))

def Laws.fitting_fits(xs, r, h):
  fit_fits(xs, r, h)

# a record of one step that fits is kept: it is the step's record, which
# fits too, or one of the rest
def fit_all.step(
  b: Bool,
  +x: R.Record,
  -kept: List<&2, R.Record>,
  -xs: List<&2, R.Record>,
  +r: R.Record,
  eb: {R.Record.fits(x) == b : Bool},
  ok: {R.Record.fits(r) == True{} : Bool},
  h: D1.Elem(R.Record, r, x <> xs),
  ih: D1.Elem(R.Record, r, xs) -> D1.Elem(R.Record, r, kept)
) -> D1.Elem(R.Record, r, R.Record.fitting.put(b, x, kept)):
  match b:
    case True{}:
      match h:
        case Inl{e}:
          Inl{e}
        case Inr{hr}:
          Inr{ih(hr)}
    case False{}:
      match h:
        case Inl{e}:
          Empty.absurd(D1.Elem(R.Record, r, kept),
            M1.clash(Equal.trans(Bool, False{}, R.Record.fits(x), True{},
              Equal.sym(Bool, R.Record.fits(x), False{}, eb),
              Equal.trans(Bool, R.Record.fits(x), R.Record.fits(r), True{},
                Equal.cong(R.Record, Bool, y => R.Record.fits(y), x, r,
                  Equal.sym(R.Record, r, x, e)),
                ok))))
        case Inr{hr}:
          ih(hr)

# fitting keeps every record it is given that fits
def fit_all(
  xs: List<&2, R.Record>,
  +r: R.Record,
  h: D1.Elem(R.Record, r, xs),
  +ok: {R.Record.fits(r) == True{} : Bool}
) -> D1.Elem(R.Record, r, R.Record.fitting(xs)):
  match xs:
    case Nil{}:
      Empty.absurd(D1.Elem(R.Record, r, []), h)
    case Con{+x, rest}:
      fit_all.step(R.Record.fits(x), x, R.Record.fitting(rest), rest, r, {==}, ok, h,
        hr => fit_all(rest, r, hr, ok))

def Laws.fitting_all(xs, r, h, ok):
  fit_all(xs, r, h, ok)
