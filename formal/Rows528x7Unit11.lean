import OffsetCore
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x7b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b9 : table 528 (((values j528x7).drop 72).take 8) = part528x7b9 := by decide +kernel
#print axioms check_part528x7b9
def part528x7b10 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b10 : table 528 (((values j528x7).drop 80).take 8) = part528x7b10 := by decide +kernel
#print axioms check_part528x7b10
def part528x7b11 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b11 : table 528 (((values j528x7).drop 88).take 8) = part528x7b11 := by decide +kernel
#print axioms check_part528x7b11
def part528x7b12 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b12 : table 528 (((values j528x7).drop 96).take 8) = part528x7b12 := by decide +kernel
#print axioms check_part528x7b12
end Five.Test.Offsets
