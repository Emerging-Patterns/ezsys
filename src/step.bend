# ezsys/src/step: every decision the file and environment helpers make. It
# does no IO; src/sys.bend runs the effects and acts on these answers
# (trusted in src/sys.bend).
import Base
import ./errno.bend as Err

# after one read: read again with the text so far, or stop with an answer
type Read is Type:
  ReadMore{text: String}
  ReadStop{answer: Result<&1, &1, U32 & String, String>}

# after the temporary file is written: rename it, or stop with a failure
type Save is Type:
  SaveMove{}
  SaveStop{error: U32 & String}

# the bytes one read asks for: the file's size, and at least 64 KiB
def read.chunk(size: U32) -> U32:
  U32.max(size, 65536)

# a chunk that is empty ends the file; any other is appended
def read.more(empty: Bool, text: String, got: String) -> Read:
  match empty:
    case True{}:
      ReadStop{Done{got}}
    case False{}:
      ReadMore{got ++ text}

# what one read's answer means, with the text read before it
def read.step(res: Result<&1, &1, U32 & String, String>, got: String) -> Read:
  match res:
    case Fail{error}:
      ReadStop{Fail{error}}
    case Done{+text}:
      read.more(String.is_empty(text), text, got)

# the answer when a file has not ended after every read file.read makes
def read.spent() -> Result<&1, &1, U32 & String, String>:
  Fail{(27, "ezsys: file.read: the file did not end")}

# where file.save writes before it renames
def save.tmp(path: String) -> String:
  path ++ ".tmp"

# what the temporary file's write answer means
def save.step(res: Result<&1, &1, U32 & String, Unit>) -> Save:
  match res:
    case Fail{error}:
      SaveStop{error}
    case Done{_u}:
      SaveMove{}

# an environment variable's value, or the fallback when it is unset
def env.pick(
  res: Result<&1, &1, U32 & String, String>,
  fallback: String
) -> String:
  match res:
    case Fail{_error}:
      fallback
    case Done{value}:
      value

# the most characters of a bad value a message writes
def env.num.most() -> Nat:
  12n

# a bad value as a message has it: quoted when short, else only its length
def env.num.shown(short: Bool, +value: String) -> String:
  match short:
    case True{}:
      Err.err.repr(value)
    case False{}:
      "a text of " ++ Nat.show(String.length(value)) ++ " characters"

# what is wrong with a number setting
def env.num.why(
  name: String,
  +value: String,
  least: U32,
  most: U32
) -> String:
  name ++ " is "
    ++ env.num.shown(Nat.is_le(String.length(value), env.num.most()), value)
    ++ ", not a whole number from " ++ U32.show(least) ++ " to "
    ++ U32.show(most)

# a number that was read: the answer when it is in the range, else a failure;
# 22 is `EINVAL` on Linux and macOS
def env.num.fit(
  fits: Bool,
  num: U32,
  why: Unit -> String
) -> Result<&1, &1, U32 & String, U32>:
  match fits:
    case True{}:
      Done{num}
    case False{}:
      Fail{(22, why(Unit{}))}

# a set variable's value read as a number in the range
def env.num.read(
  got: Maybe<&2, U32>,
  name: String,
  +value: String,
  +least: U32,
  +most: U32
) -> Result<&1, &1, U32 & String, U32>:
  match got:
    case None{}:
      Fail{(22, env.num.why(name, value, least, most))}
    case Some{+num}:
      env.num.fit(Bool.and(U32.is_le(least, num), U32.is_le(num, most)), num,
        _u => env.num.why(name, value, least, most))

# a number setting: the fallback when the variable is unset, the number when
# it is one in the range, else a failure that says what is wrong
def env.num(
  res: Result<&1, &1, U32 & String, String>,
  name: String,
  fallback: U32,
  +least: U32,
  +most: U32
) -> Result<&1, &1, U32 & String, U32>:
  match res:
    case Fail{_error}:
      Done{fallback}
    case Done{+value}:
      env.num.read(U32.read(value), name, value, least, most)

# the command line of a program without arguments: the program itself, and an
# argument after it is a failure that names it; 2 is the status with which
# shells and getopt programs refuse a command line
def args.none(
  name: String,
  args: List<String>
) -> Result<&1, &1, U32 & String, Unit>:
  match args:
    case _prog <> arg <> _rest:
      Fail{(2, name ++ " takes no arguments, and got " ++ Err.err.repr(arg))}
    case _:
      Done{Unit{}}

# a failed read: no file when nothing is there, any other failure as it is
def load.fail(
  absent: Bool,
  error: U32 & String
) -> Result<&1, &1, U32 & String, Maybe<&2, String>>:
  match absent:
    case True{}:
      Done{None{}}
    case False{}:
      Fail{error}

# what a read's answer means for a file that may not be there yet; errno 2
# is `ENOENT` on Linux and macOS
def load.step(
  res: Result<&1, &1, U32 & String, String>
) -> Result<&1, &1, U32 & String, Maybe<&2, String>>:
  match res:
    case Fail{(+code, why)}:
      load.fail(U32.is_eq(code, 2), (code, why))
    case Done{text}:
      Done{Some{text}}
