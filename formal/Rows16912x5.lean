import OffsetCore
import Dir16912x5

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x5b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x5b0 : table 16912 (((values j16912x5).drop 0).take 8) = part16912x5b0 := by decide +kernel
#print axioms check_part16912x5b0
theorem size16912x5 : (values j16912x5).length = 8 := by decide +kernel
#print axioms size16912x5
end Five.Test.Offsets
