# ezsys/src/dir: every decision dir.list makes. It does no IO; src/sys.bend
# reads a directory's raw entry names with its own effect (trusted in
# src/sys.bend) and hands them here. The answer drops exactly "." and ".."
# and sorts the rest ascending by String.order, which compares code points
# one by one: that is the bytewise order of their UTF-8 encodings.
import Base

# whether a name is "." or ".."
def dir.dot(+name: String) -> Bool:
  Bool.or(String.eq(name, "."), String.eq(name, ".."))

# two ascending runs of names merged onto done, which holds the names already
# merged, last first. x and xt are the first run, y and yt the second, and
# first is whether x is no greater than y: each step moves one name to done
# and makes one comparison, for the next step.
def dir.merge.go(
  xt: List<&2, String>,
  yt: List<&2, String>,
  first: Bool,
  +x: String,
  +y: String,
  done: List<&2, String>
) -> List<&2, String>:
  match xt yt first:
    case Nil{} _ True{}:
      List.reverse.go(&2, String, Con{x, done}, Con{y, yt})
    case Con{+next, rest} _ True{}:
      dir.merge.go(rest, yt, String.is_le(next, y), next, y, Con{x, done})
    case _ Nil{} False{}:
      List.reverse.go(&2, String, Con{y, done}, Con{x, xt})
    case _ Con{+next, rest} False{}:
      dir.merge.go(xt, rest, String.is_le(x, next), x, next, Con{y, done})

# two ascending runs of names merged into one
def dir.merge(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  match xs ys:
    case Nil{} _:
      ys
    case Con{x, xt} Nil{}:
      Con{x, xt}
    case Con{+x, xt} Con{+y, yt}:
      dir.merge.go(xt, yt, String.is_le(x, y), x, y, Nil{})

# a run added to the runs waiting to be merged. Slot n is empty or holds 2^n
# runs merged into one, and adding a run carries through the full slots as
# adding one to a binary number does, so no name is merged more than about
# log2 of the number of runs times.
def dir.push(
  slots: List<&2, List<&2, String>>,
  run: List<&2, String>
) -> List<&2, List<&2, String>>:
  match slots:
    case Nil{}:
      [run]
    case Con{Nil{}, rest}:
      Con{run, rest}
    case Con{Con{x, xt}, rest}:
      Con{Nil{}, dir.push(rest, dir.merge(Con{x, xt}, run))}

# the waiting runs and one more merged into one
def dir.merge.all(
  slots: List<&2, List<&2, String>>,
  run: List<&2, String>
) -> List<&2, String>:
  match slots:
    case Nil{}:
      run
    case Con{xs, rest}:
      dir.merge.all(rest, dir.merge(xs, run))

# the names xs, x, y and those of run and slots sorted. y and run are the
# ascending run being read, and first is whether x, the name read after y, is
# no greater than y: then x goes in front of the run, else the run is done and
# x begins the next.
def dir.sort.go(
  xs: List<&2, String>,
  first: Bool,
  +x: String,
  y: String,
  run: List<&2, String>,
  slots: List<&2, List<&2, String>>
) -> List<&2, String>:
  match xs first:
    case Nil{} True{}:
      dir.merge.all(slots, Con{x, Con{y, run}})
    case Nil{} False{}:
      dir.merge.all(dir.push(slots, Con{y, run}), [x])
    case Con{+next, rest} True{}:
      dir.sort.go(rest, String.is_le(next, x), next, x, Con{y, run}, slots)
    case Con{+next, rest} False{}:
      dir.sort.go(rest, String.is_le(next, x), next, x, Nil{},
        dir.push(slots, Con{y, run}))

# a list sorted ascending by String.order: a merge sort that starts from the
# runs already in the list, which it reads as names that fall one after the
# other. Every loop over names ends in its own call, so a long list needs no
# deep stack.
def dir.sort(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, Nil{}}:
      [x]
    case Con{+y, Con{+x, rest}}:
      dir.sort.go(rest, String.is_le(x, y), x, y, Nil{}, Nil{})

# a name in front of the names kept, unless it is "." or ".."
def dir.keep.add(
  dot: Bool,
  name: String,
  kept: List<&2, String>
) -> List<&2, String>:
  match dot:
    case True{}:
      kept
    case False{}:
      Con{name, kept}

# the names that are not "." or "..", last first, in front of those kept
# already. Last first is what dir.sort wants: names the host lists in order
# reach it as one run.
def dir.keep(
  xs: List<&2, String>,
  kept: List<&2, String>
) -> List<&2, String>:
  match xs:
    case Nil{}:
      kept
    case Con{+name, rest}:
      dir.keep(rest, dir.keep.add(dir.dot(name), name, kept))

# what dir.list answers for the raw names a directory read gave
def dir.names(raw: List<&2, String>) -> List<&2, String>:
  dir.sort(dir.keep(raw, Nil{}))

# what dir.list answers for a directory read's answer: its names, or the
# failure unchanged
def dir.step(
  res: Result<&1, &1, U32 & String, List<&2, String>>
) -> Result<&1, &1, U32 & String, List<&2, String>>:
  match res:
    case Fail{error}:
      Fail{error}
    case Done{raw}:
      Done{dir.names(raw)}
