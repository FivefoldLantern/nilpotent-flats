import Rows16400x2Unit0
import Rows16400x2Unit1
import Rows16400x2Unit2
import Rows16400x2Unit3
import Rows16400x2Unit4
import Rows16400x2Unit5
import Rows16400x2Unit6
import Rows16400x2Unit7
import Rows16400x2Unit8

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x2b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(36,36,0),(180,180,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b2 : ((List.range 12).map fun t => [cell16400x2b2i0, cell16400x2b2i1, cell16400x2b2i2, cell16400x2b2i3, cell16400x2b2i4, cell16400x2b2i5, cell16400x2b2i6, cell16400x2b2i7].foldl (fun acc v => plus acc (v[t]?.getD (0,0,0))) (0,0,0)) = part16400x2b2 := by decide +kernel
#print axioms check_part16400x2b2
end Five.Test.Offsets
