import OffsetCore
import Dir16912x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x7b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x7b0 : table 16912 (((values j16912x7).drop 0).take 8) = part16912x7b0 := by decide +kernel
#print axioms check_part16912x7b0
def part16912x7b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x7b1 : table 16912 (((values j16912x7).drop 8).take 8) = part16912x7b1 := by decide +kernel
#print axioms check_part16912x7b1
theorem size16912x7 : (values j16912x7).length = 12 := by decide +kernel
#print axioms size16912x7
end Five.Test.Offsets
