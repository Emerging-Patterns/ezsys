# proofs of laws/ListKeepAgreesWithFilter.bend
import Base
import ../src/list.bend as Lists
import ../laws/ListKeepAgreesWithFilter.bend as Laws

def Laws.keep_filter(C, A, rule, ctx, xs):
  match xs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      Equal.cong(List<&2, A>, List<&2, A>,
        zz => List.filter.put(A, hd, zz, rule(ctx)(hd)),
        Lists.list.keep(~C, ~A, ~rule, ctx, tl),
        List.filter(~A, ~(x => rule(ctx)(x)), tl),
        Laws.keep_filter(~C, ~A, ~rule, ~ctx, tl))

def Laws.drop_filter(C, A, rule, ctx, xs):
  Laws.keep_filter(~C, ~A, ~(c => x => Bool.not(rule(c)(x))), ~ctx, xs)

# one element on: find's answer is the head of what keep puts together
law find_at:
  for -A: Data
  for hit: Bool
  for hd: A
  for kept: List<&2, A>
  for more: Unit -> Maybe<&2, A>
  for ih: {more(Unit{}) == List.head(&2, A, kept) : Maybe<&2, A>}
  {List.find.if(A, hd, more, hit)
    == List.head(&2, A, List.filter.put(A, hd, kept, hit)) : Maybe<&2, A>}

def find_at(A, hit, hd, kept, more, ih):
  match hit:
    case True{}:
      {==}
    case False{}:
      ih

def Laws.find_head(C, A, rule, ctx, xs):
  match xs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      find_at(A, rule(ctx)(hd), hd, Lists.list.keep(~C, ~A, ~rule, ctx, tl),
        _u => Lists.list.find(~C, ~A, ~rule, ctx, tl),
        Laws.find_head(~C, ~A, ~rule, ctx, tl))
