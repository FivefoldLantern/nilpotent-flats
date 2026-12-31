import ConstantRows
import Dir528x10

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def entry528x10n0 : List Result := [(0, 0, 0), (0, 0, 0), (4, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]
theorem check_entry528x10n0 : table 528 (((values j528x10).drop 0).take 1) = entry528x10n0 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_entry528x10n0
end Five.Test.Offsets
