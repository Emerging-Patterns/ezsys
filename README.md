# ezsys

System helpers for [Bend 2](https://github.com/bendlang/bend): whole-file
reads and atomic saves, environment variables with a default, the wall
clock as ISO 8601 UTC, text templates, lists by a rule that goes by a value,
a directory's names, and a failed file operation written as Python writes an
`OSError`.

## Install

With [Bend](https://github.com/bendlang/bend) alone there is nothing to
install: import ezsys by its hub name and version, and `bend` fetches it
from [the hub](https://hub.bend-lang.com) into `~/.bend/lib` on the first
run; no install step. ezsys is built and checked on
the Bend [flake.nix](flake.nix) pins.

<!-- x-release-please-start-version -->
```
import ezsys@0.6.0.0/main.bend as Sys
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
To pin it by content instead, import `0x<hash>/main.bend`, with the hash
<https://hub.bend-lang.com/name/ezsys@0.6.0.0> answers with.
<!-- x-release-please-end -->

Or with [ez](https://github.com/Emerging-Patterns/ez), which records the
package in `ez.toml` (`ez init` makes one):

```
ez add Emerging-Patterns/ezsys
```

## Usage

| Name | Type | What it does |
| :---- | :---- | :---- |
| `file.read(path)` | `IO(Result<&1, &1, U32 & String, String>)` | the whole file's text |
| `file.load(path)` | `IO(Result<&1, &1, U32 & String, Maybe<&2, String>>)` | the whole file's text, or `None` when there is no file |
| `file.write(path, text)` | `IO(Result<&1, &1, U32 & String, Unit>)` | replaces the file's text, creating it when missing |
| `file.save(path, text)` | `IO(Result<&1, &1, U32 & String, Unit>)` | writes `path.tmp`, flushes it, renames it over `path` |
| `env.or(name, fallback)` | `IO(String)` | the variable's value, or `fallback` when it is unset |
| `env.u32(name, fallback, least, most)` | `IO(Result<&1, &1, U32 & String, U32>)` | the variable read as a whole number from `least` to `most`, or `fallback` when it is unset |
| `args.none(name)` | `IO(Result<&1, &1, U32 & String, Unit>)` | `Done` when the program was given no arguments, else a `Fail` that names the first |
| `time.now()` | `IO(U32 & U32)` | the wall clock: seconds since 1970-01-01T00:00:00Z and milliseconds |
| `time.iso(secs, ms)` | `String` | `YYYY-MM-DDTHH:MM:SS.mmmZ` |
| `time.now_iso()` | `IO(String)` | `time.iso` of `time.now()` |
| `time.civil(secs)` | `U32 & U32 & U32 & U32 & U32 & U32 & U32` | year, month, day, hour, minute, second and ISO weekday (1 Monday to 7 Sunday), UTC |
| `time.iso_week(secs)` | `U32 & U32` | the ISO 8601 week-numbering year and week |
| `time.iso_week_text(secs)` | `String` | `2026-W43`, as `date -u +%G-W%V` |
| `text.fill(template, pairs)` | `String` | every `{{key}}` replaced by its value |
| `text.fill_with(open, close, template, pairs)` | `String` | the same with other delimiters |
| `text.strip(txt)`, `text.lstrip(txt)`, `text.rstrip(txt)` | `String` | Python's `str.strip()` and its two halves, with Python's whitespace (no-break space included) |
| `text.replace(txt, old, new)` | `String` | every `old` replaced, left to right, as `str.replace` |
| `text.split(txt, sep)` | `List<&2, String>` | the pieces between every `sep`, as `str.split(sep)` |
| `text.find(txt, needle)` | `Maybe<&2, U32>` | where `needle` first starts, in code points, as `str.find` (`None` for `-1`) |
| `text.lower(txt)`, `text.upper(txt)` | `String` | `str.lower()` and `str.upper()` for ASCII, Latin-1, Latin Extended-A, Greek and Cyrillic |
| `text.pad_right(txt, width)` | `String` | `str.ljust(width)` |
| `text.truncate(txt, width)` | `String` | `txt[:width]` |
| `digits.cmp(lhs, rhs)` | `Cmp` | two strings of digits in numeric order, any length |
| `list.map(~C, ~A, ~B, ~rule, ctx, xs)` | `List<&2, B>` | `rule(ctx, x)` for every `x` |
| `list.gather(~C, ~A, ~B, ~rule, ctx, xs)` | `List<&2, B>` | the lists `rule(ctx, x)`, one after the other |
| `list.keep(~C, ~A, ~rule, ctx, xs)`, `list.drop(...)` | `List<&2, A>` | the elements `rule(ctx, x)` holds for, and the others |
| `list.find(~C, ~A, ~rule, ctx, xs)` | `Maybe<&2, A>` | the first element the rule holds for |
| `list.change(~C, ~A, ~rule, ctx, xs, edit)` | `List<&2, A>` | the list with `edit` done to the first element the rule holds for |
| `dir.list(path)` | `IO(Result<&1, &1, U32 & String, List<&2, String>>)` | the directory's names, sorted, without `.` and `..` |
| `err.os(code, why, path)` | `String` | `[Errno 2] No such file or directory: '/tmp/x'` |

A failure is a value, Base's `Fail{(errno, message)}`, never an exit: match
on it, or hand it to `IO.try` to exit with it. `file.save` is the one to use
for a file another process reads: a reader sees the old text or the new,
never part of either, as long as `path` and `path.tmp` are on one
filesystem. `file.load` is the one to read it back with: a program that
starts from defaults when there is no file yet must not do so when the file
is there and could not be read, or its next save writes the defaults over
it. `time.now()` holds every second up to 2106-02-07T06:28:15Z.

`env.u32` is for a port, a count or a number of seconds. Reading one with
`env.or` and falling back when the text is no number hides a typo: the
program runs on a port nobody asked for. `env.u32` answers the fallback only
when the variable is unset, and a `Fail` for any other value that is not a
number in the range, the empty one included. `IO.try` ends the program with
its message:

```
    port : U32 <- IO.try(U32, Sys.env.u32("PORT", 8080, 1, 65535))
```

```
PORT is '80a', not a whole number from 1 to 65535
```

The message shows a value of at most 12 characters, and only the length of a
longer one, so that a token set in the wrong variable does not end up in a
log. Do not read a secret with it: `env.or` has no message at all.

`args.none` is for a program that takes no arguments: a server, or a job a
timer starts. One that never looks at its command line does its work for
whoever asks it `--help`. As the first line of `main`, this ends it instead,
with status 2:

```
    IO.try(Unit, Sys.args.none("cleanup"))
```

```
cleanup takes no arguments, and got '--help'
```

A program that does take some is better served by an argument parser such as
[shake](https://github.com/Emerging-Patterns/shake), which refuses the ones it
does not know.

<!-- x-release-please-start-version -->
```
import Base
import ezsys@0.6.0.0/main.bend as Sys

def shown(res: Result<&1, &1, U32 & String, String>) -> String:
  match res:
    case Fail{(_code, why)}:
      "could not read it: " ++ why
    case Done{text}:
      text

def main() -> IO(Unit):
  do IO<Unit>:
    +path : String <- Sys.env.or("STATE_FILE", "/tmp/state.txt")
    +now : String <- Sys.time.now_iso()
    _saved : Result<&1, &1, U32 & String, Unit> <- Sys.file.save(path,
      Sys.text.fill("saved at {{when}}\n", [("when", now)]))
    back : Result<&1, &1, U32 & String, String> <- Sys.file.read(path)
    IO.print(shown(back))
```
<!-- x-release-please-end -->

A template marker is an open delimiter, a key and a close delimiter. A key
runs to the first close delimiter, so it matches exactly, spaces included,
and markers do not nest. A value is written as it is and never scanned
again. A key no pair has, and a marker with no close, are left as written.
`text.fill_with("<!--", "-->", shell, pairs)` fills the `<!--NAME-->`
markers of an HTML shell, which keeps the shell valid HTML before it is
filled.

The `list` functions are Base's `List.map`, `List.filter` and `List.find` for a
rule that goes by a value. A `~` argument is a template, so it cannot name a
variable: `List.find(~Job, ~(job => String.eq(job.id(job), id)), jobs)` is
refused. Here the rule is handed the value with each element:

```
def job.is(id: String, job: Job) -> Bool:
  String.eq(job.id(job), id)

def rename(jobs: List<&2, Job>, +id: String, name: String) -> List<&2, Job>:
  Sys.list.change(~String, ~Job, ~job.is, id, jobs, job => job.named(job, name))
```

The value and the elements are data (`is Data`); a rule that goes by more than
one thing takes a type of your own, as a plain pair `A & B` is not data. `edit`
is an ordinary function, used at most once, so it can name variables.

`file.read` reads text: Bend's `File.read` decodes UTF-8 and writes U+FFFD
for an invalid byte. It asks for the file's size and reads it in one chunk
of at least that many bytes; a pipe or a file that grows while it is read
can take more than one, and a UTF-8 sequence cut between two chunks is read
as U+FFFD.

`dir.list` answers names, not paths, in code point order (the bytewise
order of their UTF-8, so `sorted(os.listdir(path))` in Python), with no `.`
or `..`; a symbolic link is listed by its own name and not followed. A name
that is not valid UTF-8 is answered with U+FFFD in place of the bad bytes.

`err.os(code, why, path)` writes a `Fail{(code, why)}` from a file operation
the way Python's `OSError` does: glibc's text for the common Linux codes
(the table is in [laws/StrerrorTableLookup.bend](laws/StrerrorTableLookup.bend)),
`why` for any other code, and the path as
Python's `repr` writes it.

`examples/smoke/main.bend` uses every helper:

```
git clone https://github.com/Emerging-Patterns/ezsys
cd ezsys
bend examples/smoke/main.bend -o smoke
SMOKE_DIR=/tmp ./smoke
```

## Guarantees

[LAWS.bend](LAWS.bend) lists every behavior ezsys guarantees, one file under
[laws/](laws/) each, proved by the file of the same name under
[proofs/](proofs/). What ezsys trusts rather than proves is said on the code
that assumes it. A guarantee marked pending is not guaranteed yet.
`nix flake check` runs the proof gate (`bend PROOF.bend` must print exactly
`ALL PROOFS CHECK` first), the smoke program above on the C lane, and bolt,
whose `coverage` rule, an error, checks that a law reaches every def; an
example's defs are exempt by a `# noqa: L001` naming why.

What is proved: the shape of every `time.iso` (24 characters, digits where
digits belong) and how it splits into the day's date and the time of day;
the leap and century rules at 2000, 2023, 2024 and 2100 and the boundaries
at 1970, 2000 and 2106; how a template's markers are replaced, kept or left
alone; every decision `file.read`, `file.load`, `file.save`, `env.or`, `env.u32`,
`args.none` and `dir.list` make (which names `dir.list` answers, how many
times, and in what order); and how `err.os` writes a code and a path. What is trusted: the three
effects ezsys adds (a flush-and-rename, the wall clock and a directory's
names, each a C file with a JS twin), Base's file and environment effects,
and the IO that runs them in order. The calendar for every other day is
pending ([laws/IsoWritesGregorianDate.bend](laws/IsoWritesGregorianDate.bend)).

## License

MIT, see [LICENSE](LICENSE).
