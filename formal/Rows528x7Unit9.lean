import OffsetCore
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x7b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b1 : table 528 (((values j528x7).drop 8).take 8) = part528x7b1 := by decide +kernel
#print axioms check_part528x7b1
def part528x7b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b2 : table 528 (((values j528x7).drop 16).take 8) = part528x7b2 := by decide +kernel
#print axioms check_part528x7b2
def part528x7b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b3 : table 528 (((values j528x7).drop 24).take 8) = part528x7b3 := by decide +kernel
#print axioms check_part528x7b3
def part528x7b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b4 : table 528 (((values j528x7).drop 32).take 8) = part528x7b4 := by decide +kernel
#print axioms check_part528x7b4
end Five.Test.Offsets
