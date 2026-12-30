# For every rule, value and list, `list.map(~rule, ctx, xs)` is `rule(ctx, x)`
# for each `x` of `xs`, in order and nothing else, and
# `list.gather(~rule, ctx, xs)` is the lists `rule(ctx, x)` one after the
# other: what Base's `List.concat` makes of the mapped list. A rule may use
# its element more than once.
import Base
import ./defs/Twice.bend as Twice
import ../src/list.bend as Lists

# LAW: a list of one element maps to what the rule makes of it
law map_one:
  for ~C: Data
  for ~A: Data
  for ~B: Data
  for ~rule: C -> A -> B
  for +ctx: C
  for x: A
  {Lists.list.map(~C, ~A, ~B, ~rule, ctx, [x]) == [rule(ctx)(x)]
    : List<&2, B>}

# LAW: a list in two parts maps part by part, so every element is mapped by
# itself and keeps its place
law map_append:
  for ~C: Data
  for ~A: Data
  for ~B: Data
  for ~rule: C -> A -> B
  for +ctx: C
  for xs: List<&2, A>
  for +ys: List<&2, A>
  {Lists.list.map(~C, ~A, ~B, ~rule, ctx, List.append(&2, A, xs, ys))
    == List.append(&2, B, Lists.list.map(~C, ~A, ~B, ~rule, ctx, xs),
      Lists.list.map(~C, ~A, ~B, ~rule, ctx, ys))
    : List<&2, B>}

# LAW: gather is the mapped lists, one after the other
law gather_concat:
  for ~C: Data
  for ~A: Data
  for ~B: Data
  for ~rule: C -> A -> List<&2, B>
  for +ctx: C
  for xs: List<&2, A>
  {Lists.list.gather(~C, ~A, ~B, ~rule, ctx, xs)
    == List.concat(&2, B,
      Lists.list.map(~C, ~A, ~List<&2, B>, ~rule, ctx, xs))
    : List<&2, B>}

# LAW: and with a rule that uses its element twice
law element_twice:
  for xs: List<&2, String>
  {Twice.doubled(xs) == List.concat(&2, String, Twice.pairs(xs))
    : List<&2, String>}
