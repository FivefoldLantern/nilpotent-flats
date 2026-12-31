import OffsetCore
import Dir16912x9

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x9b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x9b0 : table 16912 (((values j16912x9).drop 0).take 8) = part16912x9b0 := by decide +kernel
#print axioms check_part16912x9b0
def part16912x9b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x9b1 : table 16912 (((values j16912x9).drop 8).take 8) = part16912x9b1 := by decide +kernel
#print axioms check_part16912x9b1
def part16912x9b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x9b2 : table 16912 (((values j16912x9).drop 16).take 8) = part16912x9b2 := by decide +kernel
#print axioms check_part16912x9b2
def part16912x9b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x9b3 : table 16912 (((values j16912x9).drop 24).take 8) = part16912x9b3 := by decide +kernel
#print axioms check_part16912x9b3
def part16912x9b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x9b4 : table 16912 (((values j16912x9).drop 32).take 8) = part16912x9b4 := by decide +kernel
#print axioms check_part16912x9b4
def part16912x9b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x9b5 : table 16912 (((values j16912x9).drop 40).take 8) = part16912x9b5 := by decide +kernel
#print axioms check_part16912x9b5
def part16912x9b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x9b6 : table 16912 (((values j16912x9).drop 48).take 8) = part16912x9b6 := by decide +kernel
#print axioms check_part16912x9b6
theorem size16912x9 : (values j16912x9).length = 54 := by decide +kernel
#print axioms size16912x9
end Five.Test.Offsets
