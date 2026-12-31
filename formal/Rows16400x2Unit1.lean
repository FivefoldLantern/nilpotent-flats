import ConstantRows
import Dir16400x2

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def cell16400x2b2i0 : List Result := [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (36, 36, 0), (180, 180, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]
theorem check_cell16400x2b2i0 : table 16400 (((values j16400x2).drop 16).take 1) = cell16400x2b2i0 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_cell16400x2b2i0
end Five.Test.Offsets
