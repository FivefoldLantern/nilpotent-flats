import OffsetCore
import Dir528x4

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x4b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b0 : table 528 (((values j528x4).drop 0).take 8) = part528x4b0 := by decide +kernel
#print axioms check_part528x4b0
def part528x4b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b1 : table 528 (((values j528x4).drop 8).take 8) = part528x4b1 := by decide +kernel
#print axioms check_part528x4b1
def part528x4b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b2 : table 528 (((values j528x4).drop 16).take 8) = part528x4b2 := by decide +kernel
#print axioms check_part528x4b2
def part528x4b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b3 : table 528 (((values j528x4).drop 24).take 8) = part528x4b3 := by decide +kernel
#print axioms check_part528x4b3
def part528x4b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b4 : table 528 (((values j528x4).drop 32).take 8) = part528x4b4 := by decide +kernel
#print axioms check_part528x4b4
def part528x4b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b5 : table 528 (((values j528x4).drop 40).take 8) = part528x4b5 := by decide +kernel
#print axioms check_part528x4b5
def part528x4b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b6 : table 528 (((values j528x4).drop 48).take 8) = part528x4b6 := by decide +kernel
#print axioms check_part528x4b6
def part528x4b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b7 : table 528 (((values j528x4).drop 56).take 8) = part528x4b7 := by decide +kernel
#print axioms check_part528x4b7
def part528x4b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b8 : table 528 (((values j528x4).drop 64).take 8) = part528x4b8 := by decide +kernel
#print axioms check_part528x4b8
def part528x4b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,8,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b9 : table 528 (((values j528x4).drop 72).take 8) = part528x4b9 := by decide +kernel
#print axioms check_part528x4b9
def part528x4b10 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b10 : table 528 (((values j528x4).drop 80).take 8) = part528x4b10 := by decide +kernel
#print axioms check_part528x4b10
def part528x4b11 : List Result := [(0,0,0),(0,0,0),(0,0,0),(8,8,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x4b11 : table 528 (((values j528x4).drop 88).take 8) = part528x4b11 := by decide +kernel
#print axioms check_part528x4b11
theorem size528x4 : (values j528x4).length = 96 := by decide +kernel
#print axioms size528x4
end Five.Test.Offsets
