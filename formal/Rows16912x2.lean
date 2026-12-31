import OffsetCore
import Dir16912x2

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x2b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b0 : table 16912 (((values j16912x2).drop 0).take 8) = part16912x2b0 := by decide +kernel
#print axioms check_part16912x2b0
def part16912x2b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b1 : table 16912 (((values j16912x2).drop 8).take 8) = part16912x2b1 := by decide +kernel
#print axioms check_part16912x2b1
def part16912x2b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b2 : table 16912 (((values j16912x2).drop 16).take 8) = part16912x2b2 := by decide +kernel
#print axioms check_part16912x2b2
def part16912x2b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b3 : table 16912 (((values j16912x2).drop 24).take 8) = part16912x2b3 := by decide +kernel
#print axioms check_part16912x2b3
def part16912x2b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b4 : table 16912 (((values j16912x2).drop 32).take 8) = part16912x2b4 := by decide +kernel
#print axioms check_part16912x2b4
def part16912x2b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b5 : table 16912 (((values j16912x2).drop 40).take 8) = part16912x2b5 := by decide +kernel
#print axioms check_part16912x2b5
def part16912x2b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b6 : table 16912 (((values j16912x2).drop 48).take 8) = part16912x2b6 := by decide +kernel
#print axioms check_part16912x2b6
def part16912x2b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x2b7 : table 16912 (((values j16912x2).drop 56).take 8) = part16912x2b7 := by decide +kernel
#print axioms check_part16912x2b7
theorem size16912x2 : (values j16912x2).length = 58 := by decide +kernel
#print axioms size16912x2
end Five.Test.Offsets
