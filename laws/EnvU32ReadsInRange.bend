# For every name, fallback and range, `env.u32(name, fallback, least, most)`
# answers exactly `fallback` when the variable is not set; the number when it
# is set to one from `least` to `most`; and for every other value a `Fail` with
# errno 22 (`EINVAL`) and the message laws/EnvU32NamesBadValue.bend writes. So
# a value that is there and is no good is never answered as a missing one: a
# typo in a port is told, where the fallback would hide it.
#
# A number is what Base's `U32.read` reads: one or more digits `0` to `9` and
# nothing else, up to 4294967295. An empty value is a bad one, not a missing
# one, as in laws/EnvOrFallsBack.bend. The fallback is the caller's own and is
# not held to the range.
import Base
import ../src/step.bend as Step

# --- number settings ---

# LAW: an unset variable answers the fallback
law u32_unset:
  for code: U32
  for why: String
  for name: String
  for fallback: U32
  for least: U32
  for most: U32
  {Step.env.num(Fail{(code, why)}, name, fallback, least, most)
    == Done{fallback} : Result<&1, &1, U32 & String, U32>}

# LAW: a number in the range is the answer
law u32_fits:
  for +value: String
  for +num: U32
  for name: String
  for fallback: U32
  for +least: U32
  for +most: U32
  for +reads: {U32.read(value) == Some{num} : Maybe<&2, U32>}
  for +low: {U32.is_le(least, num) == True{} : Bool}
  for +high: {U32.is_le(num, most) == True{} : Bool}
  {Step.env.num(Done{value}, name, fallback, least, most) == Done{num}
    : Result<&1, &1, U32 & String, U32>}

# LAW: a number below the range is refused
law u32_below:
  for +value: String
  for +num: U32
  for +name: String
  for fallback: U32
  for +least: U32
  for +most: U32
  for +reads: {U32.read(value) == Some{num} : Maybe<&2, U32>}
  for +low: {U32.is_le(least, num) == False{} : Bool}
  {Step.env.num(Done{value}, name, fallback, least, most)
    == Fail{(22, Step.env.num.why(name, value, least, most))}
    : Result<&1, &1, U32 & String, U32>}

# LAW: a number above the range is refused
law u32_above:
  for +value: String
  for +num: U32
  for +name: String
  for fallback: U32
  for +least: U32
  for +most: U32
  for +reads: {U32.read(value) == Some{num} : Maybe<&2, U32>}
  for +high: {U32.is_le(num, most) == False{} : Bool}
  {Step.env.num(Done{value}, name, fallback, least, most)
    == Fail{(22, Step.env.num.why(name, value, least, most))}
    : Result<&1, &1, U32 & String, U32>}

# LAW: a value that is no number is refused
law u32_unread:
  for +value: String
  for +name: String
  for fallback: U32
  for +least: U32
  for +most: U32
  for +reads: {U32.read(value) == None{} : Maybe<&2, U32>}
  {Step.env.num(Done{value}, name, fallback, least, most)
    == Fail{(22, Step.env.num.why(name, value, least, most))}
    : Result<&1, &1, U32 & String, U32>}
