# proofs of laws/ListChangeEditsFirst.bend
import Base
import ../src/list.bend as Lists
import ../laws/ListChangeEditsFirst.bend as Laws

# Unit for a list with no element, Empty for any other
def bare(-A: Data, xs: List<&2, A>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case _hd <> _tl:
      Empty

# a list with an element is not the empty one
law put_bare:
  for -A: Data
  for -G: Type
  for -hd: A
  for -tl: List<&2, A>
  for e: {hd <> tl == [] : List<&2, A>}
  G

def put_bare(A, G, hd, tl, e):
  Empty.absurd(G, (%Equal.sym(List<&2, A>, hd <> tl, [], e) : bare(A, _)
    Unit{}))

# when nothing is kept, nothing is kept of the rest
law kept_rest:
  for -A: Data
  for hit: Bool
  for -hd: A
  for -kept: List<&2, A>
  for none: {List.filter.put(A, hd, kept, hit) == [] : List<&2, A>}
  {kept == [] : List<&2, A>}

def kept_rest(A, hit, hd, kept, none):
  match hit:
    case True{}:
      put_bare(A, {kept == [] : List<&2, A>}, hd, kept, none)
    case False{}:
      none

# when nothing is kept, the change is one in the rest
law change_rest:
  for -A: Data
  for hit: Bool
  for -hd: A
  for -tl: List<&2, A>
  for -kept: List<&2, A>
  for -edit: A -> A
  for -more: (A -> A) -> List<&2, A>
  for none: {List.filter.put(A, hd, kept, hit) == [] : List<&2, A>}
  {Lists.list.change.at(A, hit, hd, tl, edit, more) == hd <> more(edit)
    : List<&2, A>}

def change_rest(A, hit, hd, tl, kept, edit, more, none):
  match hit:
    case True{}:
      put_bare(A, {edit(hd) <> tl == hd <> more(edit) : List<&2, A>}, hd, kept,
        none)
    case False{}:
      {==}

# an element the rule holds for is the one edited
law change_hit:
  for -A: Data
  for hit: Bool
  for -hd: A
  for -tl: List<&2, A>
  for -edit: A -> A
  for -more: (A -> A) -> List<&2, A>
  for yes: {hit == True{} : Bool}
  {Lists.list.change.at(A, hit, hd, tl, edit, more) == edit(hd) <> tl
    : List<&2, A>}

def change_hit(A, hit, hd, tl, edit, more, yes):
  %Equal.sym(Bool, hit, True{}, yes)
    : {Lists.list.change.at(A, _, hd, tl, edit, more) == edit(hd) <> tl
      : List<&2, A>}
  {==}

def Laws.change_first(C, A, rule, ctx, before, hit, after, edit, h_before, h_hit):
  match before:
    case Nil{}:
      change_hit(A, rule(ctx)(hit), hit, after, edit,
        again => Lists.list.change(~C, ~A, ~rule, ctx, after, again), h_hit)
    case +hd <> +tl:
      +none = h_before
      +kept = Lists.list.keep(~C, ~A, ~rule, ctx, tl)
      +rest = List.append(&2, A, tl, hit <> after)
      Equal.trans(List<&2, A>,
        Lists.list.change(~C, ~A, ~rule, ctx, hd <> rest, edit),
        hd <> Lists.list.change(~C, ~A, ~rule, ctx, rest, edit),
        hd <> List.append(&2, A, tl, edit(hit) <> after),
        change_rest(A, rule(ctx)(hd), hd, rest, kept, edit,
          again => Lists.list.change(~C, ~A, ~rule, ctx, rest, again), none),
        Equal.cong(List<&2, A>, List<&2, A>, zz => hd <> zz,
          Lists.list.change(~C, ~A, ~rule, ctx, rest, edit),
          List.append(&2, A, tl, edit(hit) <> after),
          Laws.change_first(~C, ~A, ~rule, ctx, tl, hit, after, edit,
            kept_rest(A, rule(ctx)(hd), hd, kept, none), h_hit)))

def Laws.change_none(C, A, rule, ctx, xs, edit, h_none):
  match xs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      +none = h_none
      +kept = Lists.list.keep(~C, ~A, ~rule, ctx, tl)
      Equal.trans(List<&2, A>,
        Lists.list.change(~C, ~A, ~rule, ctx, hd <> tl, edit),
        hd <> Lists.list.change(~C, ~A, ~rule, ctx, tl, edit),
        hd <> tl,
        change_rest(A, rule(ctx)(hd), hd, tl, kept, edit,
          again => Lists.list.change(~C, ~A, ~rule, ctx, tl, again), none),
        Equal.cong(List<&2, A>, List<&2, A>, zz => hd <> zz,
          Lists.list.change(~C, ~A, ~rule, ctx, tl, edit), tl,
          Laws.change_none(~C, ~A, ~rule, ctx, tl, edit,
            kept_rest(A, rule(ctx)(hd), hd, kept, none))))
