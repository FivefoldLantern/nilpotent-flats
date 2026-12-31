import OffsetCore
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def cell528x7b0i1 : List Result := [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]
theorem check_cell528x7b0i1 : table 528 (((values j528x7).drop 1).take 1) = cell528x7b0i1 := by decide +kernel
#print axioms check_cell528x7b0i1
end Five.Test.Offsets
