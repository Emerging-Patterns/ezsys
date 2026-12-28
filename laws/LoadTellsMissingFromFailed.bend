# For every path, `file.load(path)` answers exactly one of three things: the
# file's text when `file.read` read it, even when that text is empty; none
# when `file.read` failed with errno 2 (`ENOENT`: nothing is there); and any
# other failure of `file.read` unchanged. A file that is there and cannot be
# read is never answered as a missing one, so a program that writes its
# defaults when there is no file yet does not write them over a file it could
# not read.
#
# What `file.read` answers is laws/ReadStepAccumulates.bend's. A directory of
# the path that is missing, and a symbolic link to nothing, are errno 2 as
# well: the host does not tell them from a missing file.
import Base
import ../src/step.bend as Step

# LAW: a text that was read is the answer, even an empty one
law load_read:
  for text: String
  {Step.load.step(Done{text}) == Done{Some{text}}
    : Result<&1, &1, U32 & String, Maybe<&2, String>>}

# LAW: errno 2 is no file, whatever its message
law load_missing:
  for why: String
  {Step.load.step(Fail{(2, why)}) == Done{None{}}
    : Result<&1, &1, U32 & String, Maybe<&2, String>>}

# LAW: any other failure is the answer, its code and its message unchanged
law load_failed:
  for code: U32
  for why: String
  for other: {U32.is_eq(code, 2) == False{} : Bool}
  {Step.load.step(Fail{(code, why)}) == Fail{(code, why)}
    : Result<&1, &1, U32 & String, Maybe<&2, String>>}
