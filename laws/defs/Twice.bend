# lists by a rule that uses its element twice, as code: how often a value is used
# is checked in a definition, not in what a law says
import Base
import ../../src/list.bend as Lists

# every element twice
def doubled(xs: List<&2, String>) -> List<&2, String>:
  Lists.list.gather(~Unit, ~String, ~String, ~(_u => +x => [x, x]), Unit{}, xs)

# every element as a list of itself and itself
def pairs(xs: List<&2, String>) -> List<&2, List<&2, String>>:
  Lists.list.map(~Unit, ~String, ~List<&2, String>, ~(_u => +x => [x, x]),
    Unit{}, xs)
