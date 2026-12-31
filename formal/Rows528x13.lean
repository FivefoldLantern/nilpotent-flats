import ConstantRows
import Dir528x13

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x13b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(2,2,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x13b0 : table 528 (((values j528x13).drop 0).take 8) = part528x13b0 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x13b0
def part528x13b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x13b1 : table 528 (((values j528x13).drop 8).take 8) = part528x13b1 := by
  rw [← fastTable_eq]
  decide +kernel
#print axioms check_part528x13b1
theorem size528x13 : (values j528x13).length = 9 := by decide +kernel
#print axioms size528x13
end Five.Test.Offsets
