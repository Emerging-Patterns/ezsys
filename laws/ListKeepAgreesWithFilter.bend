# For every rule, value and list, `list.keep(~rule, ctx, xs)` is exactly the
# elements of `xs` that `rule(ctx, x)` holds for, in order: what Base's
# `List.filter` answers for the rule with that value put in. `list.drop` is
# exactly the others, and `list.find` is the first element that `list.keep`
# keeps, or none when it keeps none.
import Base
import ../src/list.bend as Lists

# LAW: keep is Base's filter by the rule at that value
law keep_filter:
  for ~C: Data
  for ~A: Data
  for ~rule: C -> A -> Bool
  for ~ctx: C
  for xs: List<&2, A>
  {Lists.list.keep(~C, ~A, ~rule, ctx, xs)
    == List.filter(~A, ~(x => rule(ctx)(x)), xs)
    : List<&2, A>}

# LAW: drop is Base's filter by the rule's opposite at that value
law drop_filter:
  for ~C: Data
  for ~A: Data
  for ~rule: C -> A -> Bool
  for ~ctx: C
  for xs: List<&2, A>
  {Lists.list.drop(~C, ~A, ~rule, ctx, xs)
    == List.filter(~A, ~(x => Bool.not(rule(ctx)(x))), xs)
    : List<&2, A>}

# LAW: find is the first element that is kept
law find_head:
  for ~C: Data
  for ~A: Data
  for ~rule: C -> A -> Bool
  for +ctx: C
  for xs: List<&2, A>
  {Lists.list.find(~C, ~A, ~rule, ctx, xs)
    == List.head(&2, A, Lists.list.keep(~C, ~A, ~rule, ctx, xs))
    : Maybe<&2, A>}
