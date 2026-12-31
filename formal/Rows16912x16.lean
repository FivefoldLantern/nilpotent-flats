import OffsetCore
import Dir16912x16

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16912x16b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b0 : table 16912 (((values j16912x16).drop 0).take 8) = part16912x16b0 := by decide +kernel
#print axioms check_part16912x16b0
def part16912x16b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b1 : table 16912 (((values j16912x16).drop 8).take 8) = part16912x16b1 := by decide +kernel
#print axioms check_part16912x16b1
def part16912x16b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b2 : table 16912 (((values j16912x16).drop 16).take 8) = part16912x16b2 := by decide +kernel
#print axioms check_part16912x16b2
def part16912x16b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b3 : table 16912 (((values j16912x16).drop 24).take 8) = part16912x16b3 := by decide +kernel
#print axioms check_part16912x16b3
def part16912x16b4 : List Result := [(0,0,0),(0,0,0),(10,0,0),(0,0,0),(2,0,0),(6,0,0),(6,0,0),(2,2,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b4 : table 16912 (((values j16912x16).drop 32).take 8) = part16912x16b4 := by decide +kernel
#print axioms check_part16912x16b4
def part16912x16b5 : List Result := [(0,0,0),(0,0,0),(16,4,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b5 : table 16912 (((values j16912x16).drop 40).take 8) = part16912x16b5 := by decide +kernel
#print axioms check_part16912x16b5
def part16912x16b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b6 : table 16912 (((values j16912x16).drop 48).take 8) = part16912x16b6 := by decide +kernel
#print axioms check_part16912x16b6
def part16912x16b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b7 : table 16912 (((values j16912x16).drop 56).take 8) = part16912x16b7 := by decide +kernel
#print axioms check_part16912x16b7
def part16912x16b8 : List Result := [(0,0,0),(0,0,0),(12,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b8 : table 16912 (((values j16912x16).drop 64).take 8) = part16912x16b8 := by decide +kernel
#print axioms check_part16912x16b8
def part16912x16b9 : List Result := [(0,0,0),(0,0,0),(6,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b9 : table 16912 (((values j16912x16).drop 72).take 8) = part16912x16b9 := by decide +kernel
#print axioms check_part16912x16b9
def part16912x16b10 : List Result := [(0,0,0),(0,0,0),(4,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b10 : table 16912 (((values j16912x16).drop 80).take 8) = part16912x16b10 := by decide +kernel
#print axioms check_part16912x16b10
def part16912x16b11 : List Result := [(0,0,0),(0,0,0),(4,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b11 : table 16912 (((values j16912x16).drop 88).take 8) = part16912x16b11 := by decide +kernel
#print axioms check_part16912x16b11
def part16912x16b12 : List Result := [(0,0,0),(0,0,0),(2,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16912x16b12 : table 16912 (((values j16912x16).drop 96).take 8) = part16912x16b12 := by decide +kernel
#print axioms check_part16912x16b12
theorem size16912x16 : (values j16912x16).length = 100 := by decide +kernel
#print axioms size16912x16
end Five.Test.Offsets
