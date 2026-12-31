import OffsetCore
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x7b13 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b13 : table 528 (((values j528x7).drop 104).take 8) = part528x7b13 := by decide +kernel
#print axioms check_part528x7b13
def part528x7b14 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b14 : table 528 (((values j528x7).drop 112).take 8) = part528x7b14 := by decide +kernel
#print axioms check_part528x7b14
def part528x7b15 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b15 : table 528 (((values j528x7).drop 120).take 8) = part528x7b15 := by decide +kernel
#print axioms check_part528x7b15
def part528x7b16 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b16 : table 528 (((values j528x7).drop 128).take 8) = part528x7b16 := by decide +kernel
#print axioms check_part528x7b16
end Five.Test.Offsets
