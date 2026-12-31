import OffsetCore
import Dir16912x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x1b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b0 : table 16912 (((values j16912x1).drop 0).take 8) = part16912x1b0 := by decide +kernel
#print axioms check_part16912x1b0
def part16912x1b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b1 : table 16912 (((values j16912x1).drop 8).take 8) = part16912x1b1 := by decide +kernel
#print axioms check_part16912x1b1
def part16912x1b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b2 : table 16912 (((values j16912x1).drop 16).take 8) = part16912x1b2 := by decide +kernel
#print axioms check_part16912x1b2
def part16912x1b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b3 : table 16912 (((values j16912x1).drop 24).take 8) = part16912x1b3 := by decide +kernel
#print axioms check_part16912x1b3
def part16912x1b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b4 : table 16912 (((values j16912x1).drop 32).take 8) = part16912x1b4 := by decide +kernel
#print axioms check_part16912x1b4
def part16912x1b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b5 : table 16912 (((values j16912x1).drop 40).take 8) = part16912x1b5 := by decide +kernel
#print axioms check_part16912x1b5
def part16912x1b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b6 : table 16912 (((values j16912x1).drop 48).take 8) = part16912x1b6 := by decide +kernel
#print axioms check_part16912x1b6
def part16912x1b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b7 : table 16912 (((values j16912x1).drop 56).take 8) = part16912x1b7 := by decide +kernel
#print axioms check_part16912x1b7
def part16912x1b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b8 : table 16912 (((values j16912x1).drop 64).take 8) = part16912x1b8 := by decide +kernel
#print axioms check_part16912x1b8
def part16912x1b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x1b9 : table 16912 (((values j16912x1).drop 72).take 8) = part16912x1b9 := by decide +kernel
#print axioms check_part16912x1b9
theorem size16912x1 : (values j16912x1).length = 73 := by decide +kernel
#print axioms size16912x1
end Five.Test.Offsets
