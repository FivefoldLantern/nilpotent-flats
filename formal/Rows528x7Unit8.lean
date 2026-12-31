import Rows528x7Unit0
import Rows528x7Unit1
import Rows528x7Unit2
import Rows528x7Unit3
import Rows528x7Unit4
import Rows528x7Unit5
import Rows528x7Unit6
import Rows528x7Unit7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x7b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,0,0),(0,0,0),(4,4,0),(0,0,0)]
theorem check_part528x7b0 : ((List.range 12).map fun t => [cell528x7b0i0, cell528x7b0i1, cell528x7b0i2, cell528x7b0i3, cell528x7b0i4, cell528x7b0i5, cell528x7b0i6, cell528x7b0i7].foldl (fun acc v => plus acc (v[t]?.getD (0,0,0))) (0,0,0)) = part528x7b0 := by decide +kernel
#print axioms check_part528x7b0
end Five.Test.Offsets
