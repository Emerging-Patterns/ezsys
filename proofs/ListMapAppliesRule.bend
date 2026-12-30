# proofs of laws/ListMapAppliesRule.bend
import Base
import ../src/list.bend as Lists
import ../laws/ListMapAppliesRule.bend as Laws

def Laws.map_one(_C, _A, _B, _rule, _ctx, _x):
  {==}

def Laws.map_append(C, A, B, rule, ctx, xs, ys):
  match xs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      Equal.cong(List<&2, B>, List<&2, B>, zz => rule(ctx)(hd) <> zz,
        Lists.list.map(~C, ~A, ~B, ~rule, ctx, List.append(&2, A, tl, ys)),
        List.append(&2, B, Lists.list.map(~C, ~A, ~B, ~rule, ctx, tl),
          Lists.list.map(~C, ~A, ~B, ~rule, ctx, ys)),
        Laws.map_append(~C, ~A, ~B, ~rule, ctx, tl, ys))

def Laws.gather_concat(C, A, B, rule, ctx, xs):
  match xs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      Equal.cong(List<&2, B>, List<&2, B>,
        zz => List.append(&2, B, rule(ctx)(hd), zz),
        Lists.list.gather(~C, ~A, ~B, ~rule, ctx, tl),
        List.concat(&2, B,
          Lists.list.map(~C, ~A, ~List<&2, B>, ~rule, ctx, tl)),
        Laws.gather_concat(~C, ~A, ~B, ~rule, ctx, tl))

def Laws.element_twice(xs):
  Laws.gather_concat(~Unit, ~String, ~String, ~(_u => +x => [x, x]), Unit{},
    xs)
