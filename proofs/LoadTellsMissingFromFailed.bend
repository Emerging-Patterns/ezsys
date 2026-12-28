# proofs of laws/LoadTellsMissingFromFailed.bend
import Base
import ../src/step.bend as Step
import ../laws/LoadTellsMissingFromFailed.bend as Laws

def Laws.load_read(_text):
  {==}

def Laws.load_missing(_why):
  {==}

def Laws.load_failed(code, why, other):
  %Equal.sym(Bool, U32.is_eq(code, 2), False{}, other)
    : {Step.load.fail(_, (code, why)) == Fail{(code, why)}
      : Result<&1, &1, U32 & String, Maybe<&2, String>>}
  {==}
