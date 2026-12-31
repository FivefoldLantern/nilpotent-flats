import OffsetCore
import Dir528x7

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x7b17 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b17 : table 528 (((values j528x7).drop 136).take 8) = part528x7b17 := by decide +kernel
#print axioms check_part528x7b17
def part528x7b18 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b18 : table 528 (((values j528x7).drop 144).take 8) = part528x7b18 := by decide +kernel
#print axioms check_part528x7b18
def part528x7b19 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b19 : table 528 (((values j528x7).drop 152).take 8) = part528x7b19 := by decide +kernel
#print axioms check_part528x7b19
def part528x7b20 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x7b20 : table 528 (((values j528x7).drop 160).take 8) = part528x7b20 := by decide +kernel
#print axioms check_part528x7b20
end Five.Test.Offsets
