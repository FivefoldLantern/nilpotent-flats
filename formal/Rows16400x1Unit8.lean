import Rows16400x1Unit0
import Rows16400x1Unit1
import Rows16400x1Unit2
import Rows16400x1Unit3
import Rows16400x1Unit4
import Rows16400x1Unit5
import Rows16400x1Unit6
import Rows16400x1Unit7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(12,0,0),(0,0,0),(12,12,0),(0,0,0)]
theorem check_part16400x1b0 : ((List.range 12).map fun t => [cell16400x1b0i0, cell16400x1b0i1, cell16400x1b0i2, cell16400x1b0i3, cell16400x1b0i4, cell16400x1b0i5, cell16400x1b0i6, cell16400x1b0i7].foldl (fun acc v => plus acc (v[t]?.getD (0,0,0))) (0,0,0)) = part16400x1b0 := by decide +kernel
#print axioms check_part16400x1b0
end Five.Test.Offsets
