import OffsetCore
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x7b21 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b21 : table 528 (((values j528x7).drop 168).take 8) = part528x7b21 := by decide +kernel
#print axioms check_part528x7b21
def part528x7b22 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b22 : table 528 (((values j528x7).drop 176).take 8) = part528x7b22 := by decide +kernel
#print axioms check_part528x7b22
def part528x7b23 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b23 : table 528 (((values j528x7).drop 184).take 8) = part528x7b23 := by decide +kernel
#print axioms check_part528x7b23
end Five.Test.Offsets
