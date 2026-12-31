import ConstantRows
import Dir528x11

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x11b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b0 : table 528 (((values j528x11).drop 0).take 8) = part528x11b0 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b0
def part528x11b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b1 : table 528 (((values j528x11).drop 8).take 8) = part528x11b1 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b1
def part528x11b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b2 : table 528 (((values j528x11).drop 16).take 8) = part528x11b2 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b2
def part528x11b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b3 : table 528 (((values j528x11).drop 24).take 8) = part528x11b3 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b3
def part528x11b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,8,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b4 : table 528 (((values j528x11).drop 32).take 8) = part528x11b4 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b4
def part528x11b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(8,8,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b5 : table 528 (((values j528x11).drop 40).take 8) = part528x11b5 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b5
def part528x11b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,8,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b6 : table 528 (((values j528x11).drop 48).take 8) = part528x11b6 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b6
def part528x11b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b7 : table 528 (((values j528x11).drop 56).take 8) = part528x11b7 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b7
def part528x11b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b8 : table 528 (((values j528x11).drop 64).take 8) = part528x11b8 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b8
def part528x11b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b9 : table 528 (((values j528x11).drop 72).take 8) = part528x11b9 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b9
def part528x11b10 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b10 : table 528 (((values j528x11).drop 80).take 8) = part528x11b10 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b10
def part528x11b11 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x11b11 : table 528 (((values j528x11).drop 88).take 8) = part528x11b11 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x11b11
theorem size528x11 : (values j528x11).length = 94 := by decide +kernel
#print axioms size528x11
end Five.Test.Offsets
