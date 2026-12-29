# proofs of laws/EnvU32NamesBadValue.bend
import Base
import ../src/step.bend as Step
import ../src/errno.bend as Err
import ../laws/EnvU32NamesBadValue.bend as Laws

def Laws.why_short(name, value, least, most, short):
  %Equal.sym(Bool, Nat.is_le(String.length(value), 12n), True{}, short)
    : {name ++ " is " ++ Step.env.num.shown(_, value)
        ++ ", not a whole number from " ++ U32.show(least) ++ " to "
        ++ U32.show(most)
      == name ++ " is " ++ Err.err.repr(value) ++ ", not a whole number from "
        ++ U32.show(least) ++ " to " ++ U32.show(most) : String}
  {==}

def Laws.why_long(name, value, least, most, long):
  %Equal.sym(Bool, Nat.is_le(String.length(value), 12n), False{}, long)
    : {name ++ " is " ++ Step.env.num.shown(_, value)
        ++ ", not a whole number from " ++ U32.show(least) ++ " to "
        ++ U32.show(most)
      == name ++ " is "
        ++ ("a text of " ++ Nat.show(String.length(value)) ++ " characters")
        ++ ", not a whole number from " ++ U32.show(least) ++ " to "
        ++ U32.show(most) : String}
  {==}
