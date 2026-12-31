import OffsetCore
import Dir16400x2

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x2b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b0 : table 16400 (((values j16400x2).drop 0).take 8) = part16400x2b0 := by decide +kernel
#print axioms check_part16400x2b0
def part16400x2b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b1 : table 16400 (((values j16400x2).drop 8).take 8) = part16400x2b1 := by decide +kernel
#print axioms check_part16400x2b1
end Five.Test.Offsets
