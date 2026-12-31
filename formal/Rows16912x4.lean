import OffsetCore
import Dir16912x4

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x4b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x4b0 : table 16912 (((values j16912x4).drop 0).take 8) = part16912x4b0 := by decide +kernel
#print axioms check_part16912x4b0
def part16912x4b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x4b1 : table 16912 (((values j16912x4).drop 8).take 8) = part16912x4b1 := by decide +kernel
#print axioms check_part16912x4b1
theorem size16912x4 : (values j16912x4).length = 13 := by decide +kernel
#print axioms size16912x4
end Five.Test.Offsets
