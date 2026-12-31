import Rows16400x2Unit0
import Rows16400x2Unit1
import Rows16400x2Unit2
import Rows16400x2Unit3
import Rows16400x2Unit4
import Rows16400x2Unit5
import Rows16400x2Unit6
import Rows16400x2Unit7
import Rows16400x2Unit8
import Rows16400x2Unit9
import Rows16400x2Unit10
import Rows16400x2Unit11
import Rows16400x2Unit12
import Rows16400x2Unit13
import Rows16400x2Unit14
import Rows16400x2Unit15
import Rows16400x2Unit16

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x2b12 : List Result := [(0,0,0),(0,0,0),(18,6,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b12 : ((List.range 12).map fun t => [cell16400x2b12i0, cell16400x2b12i1, cell16400x2b12i2, cell16400x2b12i3].foldl (fun acc v => plus acc (v[t]?.getD (0,0,0))) (0,0,0)) = part16400x2b12 := by decide +kernel
#print axioms check_part16400x2b12
end Five.Test.Offsets
