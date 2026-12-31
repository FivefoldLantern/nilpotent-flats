import OffsetCore
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x7b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b5 : table 528 (((values j528x7).drop 40).take 8) = part528x7b5 := by decide +kernel
#print axioms check_part528x7b5
def part528x7b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b6 : table 528 (((values j528x7).drop 48).take 8) = part528x7b6 := by decide +kernel
#print axioms check_part528x7b6
def part528x7b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b7 : table 528 (((values j528x7).drop 56).take 8) = part528x7b7 := by decide +kernel
#print axioms check_part528x7b7
def part528x7b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b8 : table 528 (((values j528x7).drop 64).take 8) = part528x7b8 := by decide +kernel
#print axioms check_part528x7b8
end Five.Test.Offsets
