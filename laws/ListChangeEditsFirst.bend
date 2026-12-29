# For every rule, value, edit and list, `list.change(~rule, ctx, xs, edit)` is
# `xs` with `edit` done to the first element that `rule(ctx, x)` holds for. The
# elements before it and after it are as they were, a later one the rule holds
# for included, and a list with no such element is unchanged.
import Base
import ../src/list.bend as Lists

# LAW: the first element the rule holds for is edited, and nothing around it
law change_first:
  for ~C: Data
  for ~A: Data
  for ~rule: C -> A -> Bool
  for +ctx: C
  for before: List<&2, A>
  for +hit: A
  for +after: List<&2, A>
  for edit: A -> A
  for h_before: {Lists.list.keep(~C, ~A, ~rule, ctx, before) == []
    : List<&2, A>}
  for h_hit: {rule(ctx)(hit) == True{} : Bool}
  {Lists.list.change(~C, ~A, ~rule, ctx,
      List.append(&2, A, before, hit <> after), edit)
    == List.append(&2, A, before, edit(hit) <> after)
    : List<&2, A>}

# LAW: a list with no element the rule holds for is unchanged
law change_none:
  for ~C: Data
  for ~A: Data
  for ~rule: C -> A -> Bool
  for +ctx: C
  for xs: List<&2, A>
  for edit: A -> A
  for h_none: {Lists.list.keep(~C, ~A, ~rule, ctx, xs) == [] : List<&2, A>}
  {Lists.list.change(~C, ~A, ~rule, ctx, xs, edit) == xs : List<&2, A>}
