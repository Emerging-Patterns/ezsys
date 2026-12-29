# The message of a number setting that `env.u32` refuses is, for every name,
# value and range, `<name> is <value>, not a whole number from <least> to
# <most>`. A value of at most 12 characters is written as Python's `repr`
# writes it (laws/ReprQuotesAndEscapes.bend), so `PORT is '8080\r', not a
# whole number from 1 to 65535` shows what an editor does not. Of a longer one
# the message holds nothing but its length: `a text of 40 characters`.
#
# A number up to 4294967295 has at most 10 digits, so 12 characters hold every
# likely slip. A longer value is something else put in the wrong place, a
# token perhaps, and a program that ends with this message writes it to a log.
# A secret of 12 characters or fewer is written: this function is for
# numbers, and the setting a secret belongs in is read with `env.or`, which
# has no message.
import Base
import ../src/step.bend as Step
import ../src/errno.bend as Err

# --- what a bad number setting is told as ---

# LAW: a short value is written, escaped and quoted
law why_short:
  for +name: String
  for +value: String
  for +least: U32
  for +most: U32
  for +short: {Nat.is_le(String.length(value), 12n) == True{} : Bool}
  {Step.env.num.why(name, value, least, most)
    == name ++ " is " ++ Err.err.repr(value) ++ ", not a whole number from "
      ++ U32.show(least) ++ " to " ++ U32.show(most) : String}

# LAW: of a longer value only the length is written
law why_long:
  for +name: String
  for +value: String
  for +least: U32
  for +most: U32
  for +long: {Nat.is_le(String.length(value), 12n) == False{} : Bool}
  {Step.env.num.why(name, value, least, most)
    == name ++ " is "
      ++ ("a text of " ++ Nat.show(String.length(value)) ++ " characters")
      ++ ", not a whole number from " ++ U32.show(least) ++ " to "
      ++ U32.show(most) : String}
