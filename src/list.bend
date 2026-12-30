# ezsys/src/list: lists by a rule that goes by a value. Base's List.map,
# List.filter and List.find take a rule that is closed: it names no variable,
# so "the one with this id" cannot be written with them. These hand the rule
# that value, `ctx`, with each element.
import Base

# every element as `rule` makes it, in order
def list.map(
  ~C: Data,
  ~A: Data,
  ~B: Data,
  ~rule: C -> A -> B,
  +ctx: C,
  xs: List<&2, A>
) -> List<&2, B>:
  match xs:
    case Nil{}:
      []
    case +hd <> tl:
      rule(ctx)(hd) <> list.map(~C, ~A, ~B, ~rule, ctx, tl)

# what `rule` makes of every element, one after the other
def list.gather(
  ~C: Data,
  ~A: Data,
  ~B: Data,
  ~rule: C -> A -> List<&2, B>,
  +ctx: C,
  xs: List<&2, A>
) -> List<&2, B>:
  match xs:
    case Nil{}:
      []
    case +hd <> tl:
      List.append(&2, B, rule(ctx)(hd),
        list.gather(~C, ~A, ~B, ~rule, ctx, tl))

# the elements `rule` holds for, in order
def list.keep(
  ~C: Data,
  ~A: Data,
  ~rule: C -> A -> Bool,
  +ctx: C,
  xs: List<&2, A>
) -> List<&2, A>:
  match xs:
    case Nil{}:
      []
    case +hd <> tl:
      List.filter.put(A, hd, list.keep(~C, ~A, ~rule, ctx, tl), rule(ctx)(hd))

# the elements `rule` does not hold for, in order
def list.drop(
  ~C: Data,
  ~A: Data,
  ~rule: C -> A -> Bool,
  +ctx: C,
  xs: List<&2, A>
) -> List<&2, A>:
  list.keep(~C, ~A, ~(c => x => Bool.not(rule(c)(x))), ctx, xs)

# the first element `rule` holds for
def list.find(
  ~C: Data,
  ~A: Data,
  ~rule: C -> A -> Bool,
  +ctx: C,
  xs: List<&2, A>
) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case +hd <> tl:
      List.find.if(A, hd, _u => list.find(~C, ~A, ~rule, ctx, tl),
        rule(ctx)(hd))

# `hd` changed and the rest as it is, or `hd` as it is and the rest changed
def list.change.at(
  -A: Data,
  hit: Bool,
  hd: A,
  tl: List<&2, A>,
  edit: A -> A,
  more: (A -> A) -> List<&2, A>
) -> List<&2, A>:
  match hit:
    case True{}:
      edit(hd) <> tl
    case False{}:
      hd <> more(edit)

# the list with `edit` done to the first element `rule` holds for
def list.change(
  ~C: Data,
  ~A: Data,
  ~rule: C -> A -> Bool,
  +ctx: C,
  xs: List<&2, A>,
  edit: A -> A
) -> List<&2, A>:
  match xs:
    case Nil{}:
      []
    case +hd <> +tl:
      list.change.at(A, rule(ctx)(hd), hd, tl, edit,
        again => list.change(~C, ~A, ~rule, ctx, tl, again))
