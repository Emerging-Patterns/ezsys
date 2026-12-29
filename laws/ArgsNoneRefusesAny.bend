# For every program name, `args.none(name)` answers `Done` when the command line
# holds nothing past the program itself, and for every other command line a
# `Fail` with status 2 and the message `<name> takes no arguments, and got
# <first argument>`, the argument written as Python's `repr` writes it
# (laws/ReprQuotesAndEscapes.bend). What the argument is does not matter, and
# neither does what follows it: `--help`, an empty one and a misspelled flag
# are all refused, so a program that is a server or a job never starts because
# somebody asked it how it is used.
#
# 2 is the status with which shells and getopt programs refuse a command line.
import Base
import ../src/step.bend as Step
import ../src/errno.bend as Err

# --- a program without arguments ---

# LAW: a bare command line is taken
law none_bare:
  for name: String
  for prog: String
  {Step.args.none(name, [prog]) == Done{Unit{}}
    : Result<&1, &1, U32 & String, Unit>}

# LAW: so is one that does not even name the program
law none_empty:
  for name: String
  {Step.args.none(name, []) == Done{Unit{}}
    : Result<&1, &1, U32 & String, Unit>}

# LAW: any argument is refused, and the first one named
law none_any:
  for name: String
  for prog: String
  for arg: String
  for rest: List<String>
  {Step.args.none(name, prog <> arg <> rest)
    == Fail{(2, name ++ " takes no arguments, and got " ++ Err.err.repr(arg))}
    : Result<&1, &1, U32 & String, Unit>}
