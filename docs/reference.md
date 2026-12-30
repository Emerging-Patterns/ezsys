# ezsys reference

## Function table

| Name | Type | What it does |
| :--- | :--- | :--- |
| `file.read(path)` | `IO(Result<&1, &1, U32 & String, String>)` | Whole file's UTF-8 text |
| `file.load(path)` | `IO(Result<&1, &1, U32 & String, Maybe<&2, String>>)` | Whole file's text, or `None` if missing (preserves real read errors) |
| `file.write(path, text)` | `IO(Result<&1, &1, U32 & String, Unit>)` | Write/create file |
| `file.save(path, text)` | `IO(Result<&1, &1, U32 & String, Unit>)` | Atomic save: write `path.tmp`, flush, rename over `path` |
| `env.or(name, fallback)` | `IO(String)` | Env var value, or `fallback` when unset |
| `env.u32(name, fallback, least, most)` | `IO(Result<&1, &1, U32 & String, U32>)` | Bounded whole-number env var; fails on malformed/out-of-range values |
| `args.none(name)` | `IO(Result<&1, &1, U32 & String, Unit>)` | Rejects unexpected CLI arguments (status 2 via `IO.try`) |
| `time.now()` | `IO(U32 & U32)` | Wall clock: seconds since 1970-01-01T00:00:00Z (up to 2106) and ms |
| `time.iso(secs, ms)` / `time.now_iso()` | `String` / `IO(String)` | `YYYY-MM-DDTHH:MM:SS.mmmZ` |
| `time.civil(secs)` | `U32 & ...` (7-tuple) | UTC year, month, day, hour, minute, second, ISO weekday (1–7) |
| `time.iso_week(secs)` / `time.iso_week_text(secs)` | `U32 & U32` / `String` | ISO 8601 week-numbering year/week (e.g. `2026-W43`) |
| `text.fill(template, pairs)` | `String` | Replace `{{key}}` placeholders (single pass, no nesting) |
| `text.fill_with(open, close, template, pairs)` | `String` | Same with custom delimiters (e.g. `<!--`, `-->`) |
| `text.strip` / `lstrip` / `rstrip` | `String` | Python-compatible whitespace trimming |
| `text.replace(txt, old, new)` | `String` | Left-to-right replacement |
| `text.split(txt, sep)` | `List<&2, String>` | Split on separator |
| `text.find(txt, needle)` | `Maybe<&2, U32>` | First code-point index |
| `text.lower` / `upper` | `String` | Case conversion (ASCII, Latin-1, Latin Ext-A, Greek, Cyrillic) |
| `text.pad_right` / `truncate` | `String` | Right-pad (`ljust`) or truncate to width |
| `digits.cmp(lhs, rhs)` | `Cmp` | Arbitrary-length numeric digit-string comparison |
| `list.map` / `gather` / `keep` / `drop` / `find` / `change` | `...` | Context-passing list combinators (for Bend `~` templates) |
| `dir.list(path)` | `IO(Result<..., List<&2, String>>)` | Sorted directory entry names (excluding `.` and `..`, not following symlinks) |
| `err.os(code, why, path)` | `String` | Python `OSError`-style message (e.g. `[Errno 2] No such file or directory: '/tmp/x'`) |

## Notes

- **Atomic persistence:** Pair `file.save` with `file.load` so concurrent readers never see half-written files and read errors are never mistaken for missing files.
- **Typed env & no-arg programs:** `env.u32` truncates long invalid values in error messages (at most 12 chars shown, else length only) to avoid leaking secrets in logs; use `env.or` for secrets. Use `args.none("my-daemon")` on no-argument services so `--help` or typos fail cleanly.
- **Context-passing lists:** Bend `~` template parameters cannot capture local variables. `list.*` passes a `Data` context `ctx` into `rule(ctx, elem)`:

```bend
def job.is(id: String, job: Job) -> Bool:
  String.eq(job.id(job), id)

def rename(jobs: List<&2, Job>, +id: String, name: String) -> List<&2, Job>:
  Sys.list.change(~String, ~Job, ~job.is, id, jobs, job => job.named(job, name))
```

- **Smoke example:** `bend examples/smoke/main.bend -o smoke && SMOKE_DIR=/tmp ./smoke`.
- **Guarantees:** See [LAWS.bend](../LAWS.bend) and `nix flake check` (`bend PROOF.bend` + bolt). MIT License ([LICENSE](../LICENSE)).
