import ConstantRows
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def cell16400x1b44i1 : List Result := [(0, 0, 0), (0, 0, 0), (24, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]
theorem check_cell16400x1b44i1 : table 16400 (((values j16400x1).drop 353).take 1) = cell16400x1b44i1 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_cell16400x1b44i1
end Five.Test.Offsets
