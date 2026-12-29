# proofs of laws/EnvU32ReadsInRange.bend
import Base
import ../src/step.bend as Step
import ../laws/EnvU32ReadsInRange.bend as Laws

def Laws.u32_unset(_code, _why, _name, _fallback, _least, _most):
  {==}

def Laws.u32_fits(value, num, name, _fallback, least, most, reads, low, high):
  %Equal.sym(Maybe<&2, U32>, U32.read(value), Some{num}, reads)
    : {Step.env.num.read(_, name, value, least, most) == Done{num}
      : Result<&1, &1, U32 & String, U32>}
  %Equal.sym(Bool, U32.is_le(least, num), True{}, low)
    : {Step.env.num.fit(Bool.and(_, U32.is_le(num, most)), num,
        _u => Step.env.num.why(name, value, least, most)) == Done{num}
      : Result<&1, &1, U32 & String, U32>}
  %Equal.sym(Bool, U32.is_le(num, most), True{}, high)
    : {Step.env.num.fit(_, num,
        _u => Step.env.num.why(name, value, least, most)) == Done{num}
      : Result<&1, &1, U32 & String, U32>}
  {==}

def Laws.u32_below(value, num, name, _fallback, least, most, reads, low):
  %Equal.sym(Maybe<&2, U32>, U32.read(value), Some{num}, reads)
    : {Step.env.num.read(_, name, value, least, most)
      == Fail{(22, Step.env.num.why(name, value, least, most))}
      : Result<&1, &1, U32 & String, U32>}
  %Equal.sym(Bool, U32.is_le(least, num), False{}, low)
    : {Step.env.num.fit(Bool.and(_, U32.is_le(num, most)), num,
        _u => Step.env.num.why(name, value, least, most))
      == Fail{(22, Step.env.num.why(name, value, least, most))}
      : Result<&1, &1, U32 & String, U32>}
  {==}

# a number above the range fails the range test whatever its other half says
law fits_above:
  for low: Bool
  {Bool.and(low, False{}) == False{} : Bool}

def fits_above(low):
  match low:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.u32_above(value, num, name, _fallback, least, most, reads, high):
  %Equal.sym(Maybe<&2, U32>, U32.read(value), Some{num}, reads)
    : {Step.env.num.read(_, name, value, least, most)
      == Fail{(22, Step.env.num.why(name, value, least, most))}
      : Result<&1, &1, U32 & String, U32>}
  %Equal.sym(Bool, U32.is_le(num, most), False{}, high)
    : {Step.env.num.fit(Bool.and(U32.is_le(least, num), _), num,
        _u => Step.env.num.why(name, value, least, most))
      == Fail{(22, Step.env.num.why(name, value, least, most))}
      : Result<&1, &1, U32 & String, U32>}
  %Equal.sym(Bool, Bool.and(U32.is_le(least, num), False{}), False{},
    fits_above(U32.is_le(least, num)))
    : {Step.env.num.fit(_, num,
        _u => Step.env.num.why(name, value, least, most))
      == Fail{(22, Step.env.num.why(name, value, least, most))}
      : Result<&1, &1, U32 & String, U32>}
  {==}

def Laws.u32_unread(value, name, _fallback, least, most, reads):
  %Equal.sym(Maybe<&2, U32>, U32.read(value), None{}, reads)
    : {Step.env.num.read(_, name, value, least, most)
      == Fail{(22, Step.env.num.why(name, value, least, most))}
      : Result<&1, &1, U32 & String, U32>}
  {==}
