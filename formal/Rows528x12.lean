import ConstantRows
import Dir528x12

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x12b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x12b0 : table 528 (((values j528x12).drop 0).take 8) = part528x12b0 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x12b0
def part528x12b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x12b1 : table 528 (((values j528x12).drop 8).take 8) = part528x12b1 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x12b1
def part528x12b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x12b2 : table 528 (((values j528x12).drop 16).take 8) = part528x12b2 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x12b2
def part528x12b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(18,18,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x12b3 : table 528 (((values j528x12).drop 24).take 8) = part528x12b3 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x12b3
theorem size528x12 : (values j528x12).length = 30 := by decide +kernel
#print axioms size528x12
end Five.Test.Offsets
