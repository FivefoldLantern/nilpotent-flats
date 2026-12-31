import OffsetCore
import Dir16912x8

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x8b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b0 : table 16912 (((values j16912x8).drop 0).take 8) = part16912x8b0 := by decide +kernel
#print axioms check_part16912x8b0
def part16912x8b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b1 : table 16912 (((values j16912x8).drop 8).take 8) = part16912x8b1 := by decide +kernel
#print axioms check_part16912x8b1
def part16912x8b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b2 : table 16912 (((values j16912x8).drop 16).take 8) = part16912x8b2 := by decide +kernel
#print axioms check_part16912x8b2
def part16912x8b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b3 : table 16912 (((values j16912x8).drop 24).take 8) = part16912x8b3 := by decide +kernel
#print axioms check_part16912x8b3
def part16912x8b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b4 : table 16912 (((values j16912x8).drop 32).take 8) = part16912x8b4 := by decide +kernel
#print axioms check_part16912x8b4
def part16912x8b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b5 : table 16912 (((values j16912x8).drop 40).take 8) = part16912x8b5 := by decide +kernel
#print axioms check_part16912x8b5
def part16912x8b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b6 : table 16912 (((values j16912x8).drop 48).take 8) = part16912x8b6 := by decide +kernel
#print axioms check_part16912x8b6
def part16912x8b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(4,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b7 : table 16912 (((values j16912x8).drop 56).take 8) = part16912x8b7 := by decide +kernel
#print axioms check_part16912x8b7
def part16912x8b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b8 : table 16912 (((values j16912x8).drop 64).take 8) = part16912x8b8 := by decide +kernel
#print axioms check_part16912x8b8
def part16912x8b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b9 : table 16912 (((values j16912x8).drop 72).take 8) = part16912x8b9 := by decide +kernel
#print axioms check_part16912x8b9
def part16912x8b10 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x8b10 : table 16912 (((values j16912x8).drop 80).take 8) = part16912x8b10 := by decide +kernel
#print axioms check_part16912x8b10
theorem size16912x8 : (values j16912x8).length = 84 := by decide +kernel
#print axioms size16912x8
end Five.Test.Offsets
