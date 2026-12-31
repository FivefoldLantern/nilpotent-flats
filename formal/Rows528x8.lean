import OffsetCore
import Dir528x8

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x8b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b0 : table 528 (((values j528x8).drop 0).take 8) = part528x8b0 := by decide +kernel
#print axioms check_part528x8b0
def part528x8b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b1 : table 528 (((values j528x8).drop 8).take 8) = part528x8b1 := by decide +kernel
#print axioms check_part528x8b1
def part528x8b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b2 : table 528 (((values j528x8).drop 16).take 8) = part528x8b2 := by decide +kernel
#print axioms check_part528x8b2
def part528x8b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b3 : table 528 (((values j528x8).drop 24).take 8) = part528x8b3 := by decide +kernel
#print axioms check_part528x8b3
def part528x8b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b4 : table 528 (((values j528x8).drop 32).take 8) = part528x8b4 := by decide +kernel
#print axioms check_part528x8b4
def part528x8b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b5 : table 528 (((values j528x8).drop 40).take 8) = part528x8b5 := by decide +kernel
#print axioms check_part528x8b5
def part528x8b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b6 : table 528 (((values j528x8).drop 48).take 8) = part528x8b6 := by decide +kernel
#print axioms check_part528x8b6
def part528x8b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b7 : table 528 (((values j528x8).drop 56).take 8) = part528x8b7 := by decide +kernel
#print axioms check_part528x8b7
def part528x8b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b8 : table 528 (((values j528x8).drop 64).take 8) = part528x8b8 := by decide +kernel
#print axioms check_part528x8b8
def part528x8b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b9 : table 528 (((values j528x8).drop 72).take 8) = part528x8b9 := by decide +kernel
#print axioms check_part528x8b9
def part528x8b10 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b10 : table 528 (((values j528x8).drop 80).take 8) = part528x8b10 := by decide +kernel
#print axioms check_part528x8b10
def part528x8b11 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b11 : table 528 (((values j528x8).drop 88).take 8) = part528x8b11 := by decide +kernel
#print axioms check_part528x8b11
def part528x8b12 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x8b12 : table 528 (((values j528x8).drop 96).take 8) = part528x8b12 := by decide +kernel
#print axioms check_part528x8b12
theorem size528x8 : (values j528x8).length = 100 := by decide +kernel
#print axioms size528x8
end Five.Test.Offsets
