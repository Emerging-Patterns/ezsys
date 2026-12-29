# proofs of laws/DirListKeepsEveryName.bend
import Base
import ../src/dir.bend as Dir
import ../laws/DirListKeepsEveryName.bend as Laws
import ./lemmas/BoolFacts.bend as M1

# --- equal texts ---

# bits that compare equal are equal
law bool_cmp_eq:
  for a: Bool
  for b: Bool
  for e: {Cmp.is_eq(Bool.cmp(a, b)) == True{} : Bool}
  {a == b : Bool}

def bool_cmp_eq(a, b, e):
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      M1.gone(&1, {False{} == True{} : Bool}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case True{} False{}:
      M1.gone(&1, {True{} == False{} : Bool}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case True{} True{}:
      {==}

# a word comparison that ends equal had equal rest
law fin_eq_t:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for e: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}
  {Cmp.is_eq(t) == True{} : Bool}

def fin_eq_t(_ab, _bb, t, e):
  match t:
    case LT{}:
      M1.gone(&1, {False{} == True{} : Bool}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case EQ{}:
      {==}
    case GT{}:
      M1.gone(&1, {False{} == True{} : Bool}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))

# a word comparison that ends equal had equal first bits
law fin_eq_h:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for e: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}
  {Cmp.is_eq(Bool.cmp(ab, bb)) == True{} : Bool}

def fin_eq_h(ab, bb, t, e):
  match t:
    case LT{}:
      M1.gone(&1, {Cmp.is_eq(Bool.cmp(ab, bb)) == True{} : Bool},
        M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case EQ{}:
      e
    case GT{}:
      M1.gone(&1, {Cmp.is_eq(Bool.cmp(ab, bb)) == True{} : Bool},
        M1.clash(Equal.sym(Bool, False{}, True{}, e)))

# words that compare equal are equal
law word_cmp_eq:
  for n: Nat
  for +a: Word(n)
  for +b: Word(n)
  for +e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}
  {a == b : Word(n)}

def word_cmp_eq(n, a, b, e):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          %bool_cmp_eq(ab, bb, fin_eq_h(ab, bb, Word.cmp(p, at, bt), e))
            : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{ab, w}, at, bt,
            word_cmp_eq(p, at, bt, fin_eq_t(ab, bb, Word.cmp(p, at, bt), e)))

# numbers that compare equal are equal
law u32_cmp_eq:
  for +x: U32
  for +y: U32
  for e: {Cmp.is_eq(U32.cmp(x, y)) == True{} : Bool}
  {x == y : U32}

def u32_cmp_eq(x, y, e):
  match x y:
    case U32{+a} U32{+b}:
      Equal.cong(Word(32n), U32, w => U32{w}, a, b, word_cmp_eq(32n, a, b, e))

# a text comparison that ends equal started equal
law order_eq_c:
  for +a: String
  for +b: String
  for +c: Cmp
  for e: {Cmp.is_eq(String.order.go(a, b, c)) == True{} : Bool}
  {Cmp.is_eq(c) == True{} : Bool}

def order_eq_c(a, b, c, e):
  match a b:
    case SNil{} SNil{}:
      e
    case SNil{} SCon{Chr{+y}, +t2}:
      match c:
        case LT{}:
          e
        case EQ{}:
          {==}
        case GT{}:
          e
    case SCon{Chr{+x}, +t1} SNil{}:
      match c:
        case LT{}:
          e
        case EQ{}:
          {==}
        case GT{}:
          e
    case SCon{Chr{+x}, +t1} SCon{Chr{+y}, +t2}:
      match c:
        case LT{}:
          e
        case EQ{}:
          {==}
        case GT{}:
          e

# texts whose comparison ends equal are equal
law order_eq:
  for +a: String
  for +b: String
  for +c: Cmp
  for +e: {Cmp.is_eq(String.order.go(a, b, c)) == True{} : Bool}
  {a == b : String}

def order_eq(a, b, c, e):
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{Chr{+y}, +t2}:
      match c:
        case LT{}:
          M1.gone(&1, {SNil{} == SCon{Chr{y}, t2} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
        case EQ{}:
          M1.gone(&1, {SNil{} == SCon{Chr{y}, t2} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
        case GT{}:
          M1.gone(&1, {SNil{} == SCon{Chr{y}, t2} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case SCon{Chr{+x}, +t1} SNil{}:
      match c:
        case LT{}:
          M1.gone(&1, {SCon{Chr{x}, t1} == SNil{} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
        case EQ{}:
          M1.gone(&1, {SCon{Chr{x}, t1} == SNil{} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
        case GT{}:
          M1.gone(&1, {SCon{Chr{x}, t1} == SNil{} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
    case SCon{Chr{+x}, +t1} SCon{Chr{+y}, +t2}:
      match c:
        case LT{}:
          M1.gone(&1, {SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))
        case EQ{}:
          %u32_cmp_eq(x, y, order_eq_c(t1, t2, U32.cmp(x, y), e))
            : {SCon{Chr{x}, t1} == SCon{Chr{_}, t2} : String}
          Equal.cong(String, String, s => SCon{Chr{x}, s}, t1, t2,
            order_eq(t1, t2, U32.cmp(x, y), e))
        case GT{}:
          M1.gone(&1, {SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}, M1.clash(Equal.sym(Bool, False{}, True{}, e)))

# texts String.eq calls equal are equal
law eq_sound:
  for +a: String
  for +b: String
  for e: {String.eq(a, b) == True{} : Bool}
  {a == b : String}

def eq_sound(a, b, e):
  order_eq(a, b, EQ{}, e)

# --- counting names ---

# two copies-when picks commute
law pick_swap:
  for a: Bool
  for b: Bool
  for +m: Nat
  {Laws.listed.pick(a, Laws.listed.pick(b, m))
    == Laws.listed.pick(b, Laws.listed.pick(a, m)) : Nat}

def pick_swap(a, b, _m):
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

# a pick between two equal numbers is that number
law pick_same:
  for c: Bool
  for +m: Nat
  {Bool.pick(Nat, c, m, m) == m : Nat}

def pick_same(c, _m):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# k more than the times a list holds a name: counts over many lists chain
def tally(+name: String, xs: List<&2, String>, k: Nat) -> Nat:
  match xs:
    case Nil{}:
      k
    case Con{x, rest}:
      Laws.listed.pick(String.eq(x, name), tally(name, rest, k))

# a list's own count is a tally from zero
law listed_tally:
  for +name: String
  for xs: List<&2, String>
  {Laws.listed(name, xs) == tally(name, xs, 0n) : Nat}

def listed_tally(name, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nat, Nat, m => Laws.listed.pick(String.eq(x, name), m),
        Laws.listed(name, rest), tally(name, rest, 0n), listed_tally(name, rest))

# one copy more before a list is one copy more after it
law tally_pick:
  for +name: String
  for xs: List<&2, String>
  for +b: Bool
  for +k: Nat
  {tally(name, xs, Laws.listed.pick(b, k))
    == Laws.listed.pick(b, tally(name, xs, k)) : Nat}

def tally_pick(name, xs, b, k):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Nat, tally(name, rest, Laws.listed.pick(b, k)),
        Laws.listed.pick(b, tally(name, rest, k)), tally_pick(name, rest, b, k))
        : {Laws.listed.pick(String.eq(x, name), _)
          == Laws.listed.pick(b,
            Laws.listed.pick(String.eq(x, name), tally(name, rest, k))) : Nat}
      pick_swap(String.eq(x, name), b, tally(name, rest, k))

# two lists count a name the same in either order
law tally_swap:
  for +name: String
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for +k: Nat
  {tally(name, xs, tally(name, ys, k)) == tally(name, ys, tally(name, xs, k)) : Nat}

def tally_swap(name, xs, ys, k):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Nat, tally(name, rest, tally(name, ys, k)),
        tally(name, ys, tally(name, rest, k)), tally_swap(name, rest, ys, k))
        : {Laws.listed.pick(String.eq(x, name), _)
          == tally(name, ys,
            Laws.listed.pick(String.eq(x, name), tally(name, rest, k))) : Nat}
      Equal.sym(Nat,
        tally(name, ys, Laws.listed.pick(String.eq(x, name), tally(name, rest, k))),
        Laws.listed.pick(String.eq(x, name), tally(name, ys, tally(name, rest, k))),
        tally_pick(name, ys, String.eq(x, name), tally(name, rest, k)))

# names put back from last first keep their count
law tally_done:
  for +name: String
  for done: List<&2, String>
  for +ys: List<&2, String>
  for +k: Nat
  {tally(name, List.reverse.go(&2, String, done, ys), k)
    == tally(name, done, tally(name, ys, k)) : Nat}

def tally_done(name, done, ys, k):
  match done:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, tally(name, List.reverse.go(&2, String, rest, Con{x, ys}), k),
        tally(name, rest, Laws.listed.pick(String.eq(x, name), tally(name, ys, k))),
        Laws.listed.pick(String.eq(x, name), tally(name, rest, tally(name, ys, k))),
        tally_done(name, rest, Con{x, ys}, k),
        tally_pick(name, rest, String.eq(x, name), tally(name, ys, k)))

# the count of what a merge holds: the names done, the first name of each run
# and the rest of each
def held(
  +name: String,
  done: List<&2, String>,
  x: String,
  y: String,
  xt: List<&2, String>,
  yt: List<&2, String>,
  k: Nat
) -> Nat:
  tally(name, done, Laws.listed.pick(String.eq(x, name),
    Laws.listed.pick(String.eq(y, name), tally(name, xt, tally(name, yt, k)))))

# a name moved to the names done after another is counted before it
law done_count:
  for +name: String
  for +done: List<&2, String>
  for +y: String
  for +b: Bool
  for +k: Nat
  {tally(name, Con{y, done}, Laws.listed.pick(b, k))
    == tally(name, done, Laws.listed.pick(b, Laws.listed.pick(String.eq(y, name), k))) : Nat}

def done_count(name, done, y, b, k):
  %pick_swap(String.eq(y, name), b, k)
    : {tally(name, Con{y, done}, Laws.listed.pick(b, k)) == tally(name, done, _) : Nat}
  Equal.sym(Nat,
    tally(name, done, Laws.listed.pick(String.eq(y, name), Laws.listed.pick(b, k))),
    Laws.listed.pick(String.eq(y, name), tally(name, done, Laws.listed.pick(b, k))),
    tally_pick(name, done, String.eq(y, name), Laws.listed.pick(b, k)))

# two runs merged onto names done keep every name's count
law merge_go_count:
  for +xt: List<&2, String>
  for +yt: List<&2, String>
  for first: Bool
  for +x: String
  for +y: String
  for +done: List<&2, String>
  for +name: String
  for +k: Nat
  {tally(name, Dir.dir.merge.go(xt, yt, first, x, y, done), k)
    == held(name, done, x, y, xt, yt, k) : Nat}

def merge_go_count(xt, yt, first, x, y, done, name, k):
  match xt yt first:
    case Nil{} +yr True{}:
      tally_done(name, done, Con{x, Con{y, yr}}, k)
    case Con{+z, +zt} +yr True{}:
      +left = tally(name, zt, tally(name, yr, k))
      %pick_swap(String.eq(z, name), String.eq(y, name), left)
        : {tally(name, Dir.dir.merge.go(zt, yr, String.is_le(z, y), z, y, Con{x, done}), k)
          == tally(name, done, Laws.listed.pick(String.eq(x, name), _)) : Nat}
      +rest = Laws.listed.pick(String.eq(z, name), Laws.listed.pick(String.eq(y, name), left))
      %Equal.sym(Nat, tally(name, done, Laws.listed.pick(String.eq(x, name), rest)),
        Laws.listed.pick(String.eq(x, name), tally(name, done, rest)),
        tally_pick(name, done, String.eq(x, name), rest))
        : {tally(name, Dir.dir.merge.go(zt, yr, String.is_le(z, y), z, y, Con{x, done}), k)
          == _ : Nat}
      merge_go_count(zt, yr, String.is_le(z, y), z, y, Con{x, done}, name, k)
    case +xr Nil{} False{}:
      Equal.trans(Nat, tally(name, List.reverse.go(&2, String, Con{y, done}, Con{x, xr}), k),
        tally(name, Con{y, done}, Laws.listed.pick(String.eq(x, name), tally(name, xr, k))),
        held(name, done, x, y, xr, Nil{}, k),
        tally_done(name, Con{y, done}, Con{x, xr}, k),
        done_count(name, done, y, String.eq(x, name), tally(name, xr, k)))
    case +xr Con{+z, +zt} False{}:
      +left = tally(name, zt, k)
      %Equal.sym(Nat, tally(name, xr, Laws.listed.pick(String.eq(z, name), left)),
        Laws.listed.pick(String.eq(z, name), tally(name, xr, left)),
        tally_pick(name, xr, String.eq(z, name), left))
        : {tally(name, Dir.dir.merge.go(xr, zt, String.is_le(x, z), x, z, Con{y, done}), k)
          == tally(name, done, Laws.listed.pick(String.eq(x, name),
            Laws.listed.pick(String.eq(y, name), _))) : Nat}
      %done_count(name, done, y, String.eq(x, name),
        Laws.listed.pick(String.eq(z, name), tally(name, xr, left)))
        : {tally(name, Dir.dir.merge.go(xr, zt, String.is_le(x, z), x, z, Con{y, done}), k)
          == _ : Nat}
      merge_go_count(xr, zt, String.is_le(x, z), x, z, Con{y, done}, name, k)

# two runs merged keep every name's count
law merge_count:
  for +name: String
  for +xs: List<&2, String>
  for +ys: List<&2, String>
  for +k: Nat
  {tally(name, Dir.dir.merge(xs, ys), k) == tally(name, xs, tally(name, ys, k)) : Nat}

def merge_count(name, xs, ys, k):
  match xs ys:
    case Nil{} _:
      {==}
    case Con{+x, +xt} Nil{}:
      {==}
    case Con{+x, +xt} Con{+y, +yt}:
      %Equal.sym(Nat, tally(name, xt, Laws.listed.pick(String.eq(y, name), tally(name, yt, k))),
        Laws.listed.pick(String.eq(y, name), tally(name, xt, tally(name, yt, k))),
        tally_pick(name, xt, String.eq(y, name), tally(name, yt, k)))
        : {tally(name, Dir.dir.merge(Con{x, xt}, Con{y, yt}), k)
          == Laws.listed.pick(String.eq(x, name), _) : Nat}
      merge_go_count(xt, yt, String.is_le(x, y), x, y, Nil{}, name, k)

# k more than the times the waiting runs hold a name
def tally.all(+name: String, slots: List<&2, List<&2, String>>, k: Nat) -> Nat:
  match slots:
    case Nil{}:
      k
    case Con{run, rest}:
      tally(name, run, tally.all(name, rest, k))

# a list counts a name the same before waiting runs and after them
law all_swap:
  for +name: String
  for slots: List<&2, List<&2, String>>
  for +xs: List<&2, String>
  for +k: Nat
  {tally.all(name, slots, tally(name, xs, k))
    == tally(name, xs, tally.all(name, slots, k)) : Nat}

def all_swap(name, slots, xs, k):
  match slots:
    case Nil{}:
      {==}
    case Con{+run, +rest}:
      %tally_swap(name, run, xs, tally.all(name, rest, k))
        : {tally(name, run, tally.all(name, rest, tally(name, xs, k))) == _ : Nat}
      Equal.cong(Nat, Nat, m => tally(name, run, m),
        tally.all(name, rest, tally(name, xs, k)),
        tally(name, xs, tally.all(name, rest, k)), all_swap(name, rest, xs, k))

# a run added to the waiting runs is counted with them
law push_count:
  for +name: String
  for +slots: List<&2, List<&2, String>>
  for +run: List<&2, String>
  for +k: Nat
  {tally.all(name, Dir.dir.push(slots, run), k)
    == tally(name, run, tally.all(name, slots, k)) : Nat}

def push_count(name, slots, run, k):
  match slots:
    case Nil{}:
      {==}
    case Con{Nil{}, +rest}:
      {==}
    case Con{Con{+x, +xt}, +rest}:
      +more = tally.all(name, rest, k)
      %tally_swap(name, Con{x, xt}, run, more)
        : {tally.all(name, Dir.dir.push(rest, Dir.dir.merge(Con{x, xt}, run)), k)
          == _ : Nat}
      %merge_count(name, Con{x, xt}, run, more)
        : {tally.all(name, Dir.dir.push(rest, Dir.dir.merge(Con{x, xt}, run)), k)
          == _ : Nat}
      push_count(name, rest, Dir.dir.merge(Con{x, xt}, run), k)

# merging the waiting runs with one more keeps every name's count
law merge_all_count:
  for +name: String
  for +slots: List<&2, List<&2, String>>
  for +run: List<&2, String>
  for +k: Nat
  {tally(name, Dir.dir.merge.all(slots, run), k)
    == tally.all(name, slots, tally(name, run, k)) : Nat}

def merge_all_count(name, slots, run, k):
  match slots:
    case Nil{}:
      {==}
    case Con{+xs, +rest}:
      %all_swap(name, rest, xs, tally(name, run, k))
        : {tally(name, Dir.dir.merge.all(rest, Dir.dir.merge(xs, run)), k) == _ : Nat}
      %merge_count(name, xs, run, k)
        : {tally(name, Dir.dir.merge.all(rest, Dir.dir.merge(xs, run)), k)
          == tally.all(name, rest, _) : Nat}
      merge_all_count(name, rest, Dir.dir.merge(xs, run), k)

# names counted before the waiting runs count a run added to those as well
law push_after:
  for +name: String
  for +slots: List<&2, List<&2, String>>
  for +run: List<&2, String>
  for +xs: List<&2, String>
  for +k: Nat
  {tally.all(name, Dir.dir.push(slots, run), tally(name, xs, k))
    == tally.all(name, slots, tally(name, xs, tally(name, run, k))) : Nat}

def push_after(name, slots, run, xs, k):
  %tally_swap(name, run, xs, k)
    : {tally.all(name, Dir.dir.push(slots, run), tally(name, xs, k))
      == tally.all(name, slots, _) : Nat}
  %Equal.sym(Nat, tally.all(name, slots, tally(name, run, tally(name, xs, k))),
    tally(name, run, tally.all(name, slots, tally(name, xs, k))),
    all_swap(name, slots, run, tally(name, xs, k)))
    : {tally.all(name, Dir.dir.push(slots, run), tally(name, xs, k)) == _ : Nat}
  push_count(name, slots, run, tally(name, xs, k))

# a name counted before the names to read and the waiting runs is counted
# after them
law read_pick:
  for +name: String
  for +xs: List<&2, String>
  for +slots: List<&2, List<&2, String>>
  for +z: String
  for +k: Nat
  {tally(name, xs, tally.all(name, slots, Laws.listed.pick(String.eq(z, name), k)))
    == Laws.listed.pick(String.eq(z, name), tally(name, xs, tally.all(name, slots, k)))
    : Nat}

def read_pick(name, xs, slots, z, k):
  %tally_pick(name, xs, String.eq(z, name), tally.all(name, slots, k))
    : {tally(name, xs, tally.all(name, slots, Laws.listed.pick(String.eq(z, name), k)))
      == _ : Nat}
  Equal.cong(Nat, Nat, m => tally(name, xs, m),
    tally.all(name, slots, tally(name, [z], k)),
    tally(name, [z], tally.all(name, slots, k)), all_swap(name, slots, [z], k))

# reading names into the sort keeps every name's count
law sort_go_count:
  for +xs: List<&2, String>
  for first: Bool
  for +x: String
  for +y: String
  for +run: List<&2, String>
  for +slots: List<&2, List<&2, String>>
  for +name: String
  for +k: Nat
  {tally(name, Dir.dir.sort.go(xs, first, x, y, run, slots), k)
    == tally(name, xs, tally.all(name, slots, tally(name, Con{x, Con{y, run}}, k)))
    : Nat}

def sort_go_count(xs, first, x, y, run, slots, name, k):
  match xs first:
    case Nil{} True{}:
      merge_all_count(name, slots, Con{x, Con{y, run}}, k)
    case Nil{} False{}:
      %push_after(name, slots, Con{y, run}, [x], k)
        : {tally(name, Dir.dir.merge.all(Dir.dir.push(slots, Con{y, run}), [x]), k)
          == _ : Nat}
      merge_all_count(name, Dir.dir.push(slots, Con{y, run}), [x], k)
    case Con{+z, +rest} True{}:
      %read_pick(name, rest, slots, z, tally(name, Con{x, Con{y, run}}, k))
        : {tally(name, Dir.dir.sort.go(rest, String.is_le(z, x), z, x,
          Con{y, run}, slots), k) == _ : Nat}
      sort_go_count(rest, String.is_le(z, x), z, x, Con{y, run}, slots, name, k)
    case Con{+z, +rest} False{}:
      %read_pick(name, rest, slots, z, tally(name, Con{x, Con{y, run}}, k))
        : {tally(name, Dir.dir.sort.go(rest, String.is_le(z, x), z, x, Nil{},
          Dir.dir.push(slots, Con{y, run})), k) == _ : Nat}
      %push_after(name, slots, Con{y, run}, [z, x], k)
        : {tally(name, Dir.dir.sort.go(rest, String.is_le(z, x), z, x, Nil{},
          Dir.dir.push(slots, Con{y, run})), k) == tally(name, rest, _) : Nat}
      sort_go_count(rest, String.is_le(z, x), z, x, Nil{},
        Dir.dir.push(slots, Con{y, run}), name, k)

# sorting keeps every name's count
law sort_count:
  for +name: String
  for +xs: List<&2, String>
  for +k: Nat
  {tally(name, Dir.dir.sort(xs), k) == tally(name, xs, k) : Nat}

def sort_count(name, xs, k):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      {==}
    case Con{+y, Con{+x, +rest}}:
      %tally_swap(name, rest, [y, x], k)
        : {tally(name, Dir.dir.sort.go(rest, String.is_le(x, y), x, y, Nil{}, Nil{}), k)
          == _ : Nat}
      %pick_swap(String.eq(x, name), String.eq(y, name), k)
        : {tally(name, Dir.dir.sort.go(rest, String.is_le(x, y), x, y, Nil{}, Nil{}), k)
          == tally(name, rest, _) : Nat}
      sort_go_count(rest, String.is_le(x, y), x, y, Nil{}, Nil{}, name, k)

# equal names are both dots or neither
law dot_same:
  for +x: String
  for +name: String
  for e: {String.eq(x, name) == True{} : Bool}
  {Dir.dir.dot(x) == Dir.dir.dot(name) : Bool}

def dot_same(x, name, e):
  Equal.cong(String, Bool, +s => Dir.dir.dot(s), x, name, eq_sound(x, name, e))

# what keeping raw names does to a name's count, when k is its count among the
# names kept already: a dot's stays, another name's grows by the raw names'
def keep_count.want(+name: String, xs: List<&2, String>, +k: Nat) -> Nat:
  Bool.pick(Nat, Dir.dir.dot(name), k, tally(name, xs, k))

# one raw name kept or dropped, by whether it is a dot (d) and is the name (h)
def keep_count.at(
  +name: String,
  +x: String,
  +rest: List<&2, String>,
  +kept: List<&2, String>,
  +k: Nat,
  d: Bool,
  +ed: {Dir.dir.dot(x) == d : Bool},
  h: Bool,
  +eh: {String.eq(x, name) == h : Bool}
) -> {keep_count.want(name, rest, tally(name, Dir.dir.keep.add(d, x, kept), k))
    == Bool.pick(Nat, Dir.dir.dot(name), tally(name, kept, k),
      Laws.listed.pick(h, tally(name, rest, tally(name, kept, k)))) : Nat}:
  match d h:
    case True{} True{}:
      %Equal.trans(Bool, True{}, Dir.dir.dot(x), Dir.dir.dot(name),
        Equal.sym(Bool, Dir.dir.dot(x), True{}, ed), dot_same(x, name, eh))
        : {Bool.pick(Nat, _, tally(name, kept, k), tally(name, rest, tally(name, kept, k)))
          == Bool.pick(Nat, _, tally(name, kept, k),
            1n+tally(name, rest, tally(name, kept, k))) : Nat}
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      %Equal.sym(Bool, String.eq(x, name), True{}, eh)
        : {keep_count.want(name, rest, Laws.listed.pick(_, tally(name, kept, k)))
          == Bool.pick(Nat, Dir.dir.dot(name), tally(name, kept, k),
            1n+tally(name, rest, tally(name, kept, k))) : Nat}
      %Equal.trans(Bool, False{}, Dir.dir.dot(x), Dir.dir.dot(name),
        Equal.sym(Bool, Dir.dir.dot(x), False{}, ed), dot_same(x, name, eh))
        : {Bool.pick(Nat, _, 1n+tally(name, kept, k),
            tally(name, rest, 1n+tally(name, kept, k)))
          == Bool.pick(Nat, _, tally(name, kept, k),
            1n+tally(name, rest, tally(name, kept, k))) : Nat}
      tally_pick(name, rest, True{}, tally(name, kept, k))
    case False{} False{}:
      %Equal.sym(Bool, String.eq(x, name), False{}, eh)
        : {keep_count.want(name, rest, Laws.listed.pick(_, tally(name, kept, k)))
          == keep_count.want(name, rest, tally(name, kept, k)) : Nat}
      {==}

# keeping raw names counts a name as they do, and a dot never
law keep_count:
  for +name: String
  for +xs: List<&2, String>
  for +kept: List<&2, String>
  for +k: Nat
  {tally(name, Dir.dir.keep(xs, kept), k)
    == keep_count.want(name, xs, tally(name, kept, k)) : Nat}

def keep_count(name, xs, kept, k):
  match xs:
    case Nil{}:
      Equal.sym(Nat, keep_count.want(name, Nil{}, tally(name, kept, k)),
        tally(name, kept, k), pick_same(Dir.dir.dot(name), tally(name, kept, k)))
    case Con{+x, +rest}:
      %keep_count.at(name, x, rest, kept, k, Dir.dir.dot(x), {==},
        String.eq(x, name), {==})
        : {tally(name, Dir.dir.keep(rest,
          Dir.dir.keep.add(Dir.dir.dot(x), x, kept)), k) == _ : Nat}
      keep_count(name, rest, Dir.dir.keep.add(Dir.dir.dot(x), x, kept), k)

def Laws.dir_count(raw, name):
  %Equal.sym(Nat, Laws.listed(name, Dir.dir.names(raw)),
    tally(name, Dir.dir.names(raw), 0n), listed_tally(name, Dir.dir.names(raw)))
    : {_ == Bool.pick(Nat, Dir.dir.dot(name), 0n, Laws.listed(name, raw)) : Nat}
  %Equal.sym(Nat, Laws.listed(name, raw), tally(name, raw, 0n), listed_tally(name, raw))
    : {tally(name, Dir.dir.names(raw), 0n)
      == Bool.pick(Nat, Dir.dir.dot(name), 0n, _) : Nat}
  Equal.trans(Nat, tally(name, Dir.dir.names(raw), 0n),
    tally(name, Dir.dir.keep(raw, Nil{}), 0n), keep_count.want(name, raw, 0n),
    sort_count(name, Dir.dir.keep(raw, Nil{}), 0n), keep_count(name, raw, Nil{}, 0n))
