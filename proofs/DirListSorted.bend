# proofs of laws/DirListSorted.bend
import Base
import ../src/dir.bend as Dir
import ../laws/DirListSorted.bend as Laws
import ./lemmas/BoolFacts.bend as M1

# --- order facts ---

# a comparison seen from the other side
def cflip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

# two bits compared the other way round give the flipped answer
law bool_cmp_flip:
  for a: Bool
  for b: Bool
  {Bool.cmp(b, a) == cflip(Bool.cmp(a, b)) : Cmp}

def bool_cmp_flip(a, b):
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

# the last step of a word comparison, flipped
law fin_flip:
  for +ab: Bool
  for +bb: Bool
  for t: Cmp
  {Word.cmp.fin(bb, ab, cflip(t)) == cflip(Word.cmp.fin(ab, bb, t)) : Cmp}

def fin_flip(ab, bb, t):
  match t:
    case LT{}:
      {==}
    case EQ{}:
      bool_cmp_flip(ab, bb)
    case GT{}:
      {==}

# two words compared the other way round give the flipped answer
law word_cmp_flip:
  for n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {Word.cmp(n, b, a) == cflip(Word.cmp(n, a, b)) : Cmp}

def word_cmp_flip(n, a, b):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          %Equal.sym(Cmp, Word.cmp(p, bt, at), cflip(Word.cmp(p, at, bt)),
            word_cmp_flip(p, at, bt))
            : {Word.cmp.fin(bb, ab, _) == cflip(Word.cmp.fin(ab, bb,
              Word.cmp(p, at, bt))) : Cmp}
          fin_flip(ab, bb, Word.cmp(p, at, bt))

# two numbers compared the other way round give the flipped answer
law u32_cmp_flip:
  for +x: U32
  for +y: U32
  {U32.cmp(y, x) == cflip(U32.cmp(x, y)) : Cmp}

def u32_cmp_flip(x, y):
  match x y:
    case U32{+a} U32{+b}:
      word_cmp_flip(32n, a, b)

# two texts compared the other way round give the flipped answer
law order_flip:
  for +a: String
  for +b: String
  for +c: Cmp
  {String.order.go(b, a, cflip(c)) == cflip(String.order.go(a, b, c)) : Cmp}

def order_flip(a, b, c):
  match a b:
    case SNil{} SNil{}:
      match c:
        case LT{}:
          {==}
        case EQ{}:
          {==}
        case GT{}:
          {==}
    case SNil{} SCon{Chr{+y}, +t2}:
      match c:
        case LT{}:
          {==}
        case EQ{}:
          {==}
        case GT{}:
          {==}
    case SCon{Chr{+x}, +t1} SNil{}:
      match c:
        case LT{}:
          {==}
        case EQ{}:
          {==}
        case GT{}:
          {==}
    case SCon{Chr{+x}, +t1} SCon{Chr{+y}, +t2}:
      match c:
        case LT{}:
          {==}
        case EQ{}:
          %Equal.sym(Cmp, U32.cmp(y, x), cflip(U32.cmp(x, y)),
            u32_cmp_flip(x, y))
            : {String.order.go(t2, t1, _)
              == cflip(String.order.go(t1, t2, U32.cmp(x, y))) : Cmp}
          order_flip(t1, t2, U32.cmp(x, y))
        case GT{}:
          {==}

# a comparison that is not at most is at least, the other way round
law le_flip:
  for c: Cmp
  for e: {Cmp.is_le(c) == False{} : Bool}
  {Cmp.is_le(cflip(c)) == True{} : Bool}

def le_flip(c, e):
  match c:
    case LT{}:
      M1.gone(&1, {False{} == True{} : Bool}, M1.clash(e))
    case EQ{}:
      M1.gone(&1, {True{} == True{} : Bool}, M1.clash(e))
    case GT{}:
      {==}

# String.order is total: a text not at most another is at least it
law le_total:
  for +x: String
  for +y: String
  for e: {String.is_le(x, y) == False{} : Bool}
  {String.is_le(y, x) == True{} : Bool}

def le_total(x, y, e):
  %Equal.sym(Cmp, String.order.go(y, x, EQ{}),
    cflip(String.order.go(x, y, EQ{})), order_flip(x, y, EQ{}))
    : {Cmp.is_le(_) == True{} : Bool}
  le_flip(String.order.go(x, y, EQ{}), e)

# --- sorting names ---

# a true and has a true first test
law and_true_l:
  for a: Bool
  for b: Bool
  for e: {Bool.and(a, b) == True{} : Bool}
  {a == True{} : Bool}

def and_true_l(a, _b, e):
  match a:
    case False{}:
      M1.gone(&1, {False{} == True{} : Bool},
        M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case True{}:
      {==}

# a true and has a true second test
law and_true_r:
  for a: Bool
  for b: Bool
  for e: {Bool.and(a, b) == True{} : Bool}
  {b == True{} : Bool}

def and_true_r(a, b, e):
  match a:
    case False{}:
      M1.gone(&1, {b == True{} : Bool}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case True{}:
      e

# whether next is no less than the first of the names done, and each of those
# no less than the one after it: names that ascend when read last first
def falling(done: List<&2, String>, +next: String) -> Bool:
  match done:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Bool.and(String.is_le(x, next), falling(rest, x))

# two true tests make a true and
law and_both:
  for a: Bool
  for b: Bool
  for ea: {a == True{} : Bool}
  for eb: {b == True{} : Bool}
  {Bool.and(a, b) == True{} : Bool}

def and_both(a, b, ea, eb):
  match a:
    case False{}:
      M1.no({Bool.and(False{}, b) == True{} : Bool}, ea)
    case True{}:
      eb

# names done, last first, then ascending names no less than them are ascending
law asc_done:
  for +done: List<&2, String>
  for +y: String
  for +ys: List<&2, String>
  for +ed: {falling(done, y) == True{} : Bool}
  for ey: {Laws.ascending.from(ys, y) == True{} : Bool}
  {Laws.ascending(List.reverse.go(&2, String, done, Con{y, ys})) == True{} : Bool}

def asc_done(done, y, ys, ed, ey):
  match done:
    case Nil{}:
      ey
    case Con{+x, +rest}:
      asc_done(rest, x, Con{y, ys},
        and_true_r(String.is_le(x, y), falling(rest, x), ed),
        and_both(String.is_le(x, y), Laws.ascending.from(ys, y),
          and_true_l(String.is_le(x, y), falling(rest, x), ed), ey))

# two ascending runs merged onto names done are ascending
law asc_merge_go:
  for +xt: List<&2, String>
  for +yt: List<&2, String>
  for first: Bool
  for +x: String
  for +y: String
  for +done: List<&2, String>
  for +e: {String.is_le(x, y) == first : Bool}
  for +ex: {Laws.ascending.from(xt, x) == True{} : Bool}
  for +ey: {Laws.ascending.from(yt, y) == True{} : Bool}
  for +dx: {falling(done, x) == True{} : Bool}
  for +dy: {falling(done, y) == True{} : Bool}
  {Laws.ascending(Dir.dir.merge.go(xt, yt, first, x, y, done)) == True{} : Bool}

def asc_merge_go(xt, yt, first, x, y, done, e, ex, ey, dx, dy):
  match xt yt first:
    case Nil{} +yr True{}:
      asc_done(Con{x, done}, y, yr,
        and_both(String.is_le(x, y), falling(done, x), e, dx), ey)
    case Con{+z, +zt} +yr True{}:
      asc_merge_go(zt, yr, String.is_le(z, y), z, y, Con{x, done}, {==},
        and_true_r(String.is_le(x, z), Laws.ascending.from(zt, z), ex), ey,
        and_both(String.is_le(x, z), falling(done, x),
          and_true_l(String.is_le(x, z), Laws.ascending.from(zt, z), ex), dx),
        and_both(String.is_le(x, y), falling(done, x), e, dx))
    case +xr Nil{} False{}:
      asc_done(Con{y, done}, x, xr,
        and_both(String.is_le(y, x), falling(done, y), le_total(x, y, e), dy), ex)
    case +xr Con{+z, +zt} False{}:
      asc_merge_go(xr, zt, String.is_le(x, z), x, z, Con{y, done}, {==}, ex,
        and_true_r(String.is_le(y, z), Laws.ascending.from(zt, z), ey),
        and_both(String.is_le(y, x), falling(done, y), le_total(x, y, e), dy),
        and_both(String.is_le(y, z), falling(done, y),
          and_true_l(String.is_le(y, z), Laws.ascending.from(zt, z), ey), dy))

# two ascending runs merged are ascending
law asc_merge:
  for +xs: List<&2, String>
  for +ys: List<&2, String>
  for ex: {Laws.ascending(xs) == True{} : Bool}
  for ey: {Laws.ascending(ys) == True{} : Bool}
  {Laws.ascending(Dir.dir.merge(xs, ys)) == True{} : Bool}

def asc_merge(xs, ys, ex, ey):
  match xs ys:
    case Nil{} _:
      ey
    case Con{+x, +xt} Nil{}:
      ex
    case Con{+x, +xt} Con{+y, +yt}:
      asc_merge_go(xt, yt, String.is_le(x, y), x, y, Nil{}, {==}, ex, ey, {==}, {==})

# whether every waiting run is ascending
def waiting(slots: List<&2, List<&2, String>>) -> Bool:
  match slots:
    case Nil{}:
      True{}
    case Con{run, rest}:
      Bool.and(Laws.ascending(run), waiting(rest))

# an ascending run added to ascending waiting runs keeps them so
law asc_push:
  for +slots: List<&2, List<&2, String>>
  for +run: List<&2, String>
  for +es: {waiting(slots) == True{} : Bool}
  for +er: {Laws.ascending(run) == True{} : Bool}
  {waiting(Dir.dir.push(slots, run)) == True{} : Bool}

def asc_push(slots, run, es, er):
  match slots:
    case Nil{}:
      and_both(Laws.ascending(run), True{}, er, {==})
    case Con{Nil{}, +rest}:
      and_both(Laws.ascending(run), waiting(rest), er, es)
    case Con{Con{+x, +xt}, +rest}:
      asc_push(rest, Dir.dir.merge(Con{x, xt}, run),
        and_true_r(Laws.ascending(Con{x, xt}), waiting(rest), es),
        asc_merge(Con{x, xt}, run,
          and_true_l(Laws.ascending(Con{x, xt}), waiting(rest), es), er))

# ascending waiting runs and one more merge into ascending names
law asc_merge_all:
  for +slots: List<&2, List<&2, String>>
  for +run: List<&2, String>
  for +es: {waiting(slots) == True{} : Bool}
  for +er: {Laws.ascending(run) == True{} : Bool}
  {Laws.ascending(Dir.dir.merge.all(slots, run)) == True{} : Bool}

def asc_merge_all(slots, run, es, er):
  match slots:
    case Nil{}:
      er
    case Con{+xs, +rest}:
      asc_merge_all(rest, Dir.dir.merge(xs, run),
        and_true_r(Laws.ascending(xs), waiting(rest), es),
        asc_merge(xs, run, and_true_l(Laws.ascending(xs), waiting(rest), es), er))

# names read onto an ascending run and ascending waiting runs sort ascending
law asc_sort_go:
  for +xs: List<&2, String>
  for first: Bool
  for +x: String
  for +y: String
  for +run: List<&2, String>
  for +slots: List<&2, List<&2, String>>
  for +e: {String.is_le(x, y) == first : Bool}
  for +er: {Laws.ascending.from(run, y) == True{} : Bool}
  for +es: {waiting(slots) == True{} : Bool}
  {Laws.ascending(Dir.dir.sort.go(xs, first, x, y, run, slots)) == True{} : Bool}

def asc_sort_go(xs, first, x, y, run, slots, e, er, es):
  match xs first:
    case Nil{} True{}:
      asc_merge_all(slots, Con{x, Con{y, run}}, es,
        and_both(String.is_le(x, y), Laws.ascending.from(run, y), e, er))
    case Nil{} False{}:
      asc_merge_all(Dir.dir.push(slots, Con{y, run}), [x],
        asc_push(slots, Con{y, run}, es, er), {==})
    case Con{+z, +rest} True{}:
      asc_sort_go(rest, String.is_le(z, x), z, x, Con{y, run}, slots, {==},
        and_both(String.is_le(x, y), Laws.ascending.from(run, y), e, er), es)
    case Con{+z, +rest} False{}:
      asc_sort_go(rest, String.is_le(z, x), z, x, Nil{},
        Dir.dir.push(slots, Con{y, run}), {==}, {==},
        asc_push(slots, Con{y, run}, es, er))

# sorted names are ascending
law asc_sort:
  for +xs: List<&2, String>
  {Laws.ascending(Dir.dir.sort(xs)) == True{} : Bool}

def asc_sort(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      {==}
    case Con{+y, Con{+x, +rest}}:
      asc_sort_go(rest, String.is_le(x, y), x, y, Nil{}, Nil{}, {==}, {==}, {==})

def Laws.dir_sorted(raw):
  asc_sort(Dir.dir.keep(raw, Nil{}))
