![ezsys](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/ezsys.png)

# ezsys

System helpers for [Bend 2](https://github.com/bendlang/bend): files, environment variables, wall clock, text templates, and directories.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import ezsys@0.8.0.0/main.bend as Sys
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/ezsys@0.8.0.0>.
<!-- x-release-please-end -->

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/ezsys
```

## Usage

<!-- x-release-please-start-version -->
```bend
import Base
import ezsys@0.8.0.0/main.bend as Sys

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
