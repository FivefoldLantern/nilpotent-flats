import Rows528x10Case0
import Rows528x10Case1
import Rows528x10Case2
import Rows528x10Case3
import Rows528x10Case4
import Rows528x10Case5
import Rows528x10Case6
import Rows528x10Case7
import Rows528x10Case8

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x10b0 : List Result := [(0,0,0),(0,0,0),(28,4,0),(0,0,0),(2,0,0),(6,0,0),(6,0,0),(2,2,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x10b0 : ((List.range 12).map fun t => [entry528x10n0, entry528x10n1, entry528x10n2, entry528x10n3, entry528x10n4, entry528x10n5, entry528x10n6, entry528x10n7].foldl (fun acc v => plus acc (v[t]?.getD (0,0,0))) (0,0,0)) = part528x10b0 := by decide +kernel
#print axioms check_part528x10b0
theorem size528x10 : (values j528x10).length = 111 := by decide +kernel
#print axioms size528x10
end Five.Test.Offsets
