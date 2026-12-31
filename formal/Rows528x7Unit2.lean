import ConstantRows
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def cell528x7b0i2 : List Result := [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (4, 0, 0), (0, 0, 0), (4, 4, 0), (0, 0, 0)]
theorem check_cell528x7b0i2 : table 528 (((values j528x7).drop 2).take 1) = cell528x7b0i2 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_cell528x7b0i2
end Five.Test.Offsets
