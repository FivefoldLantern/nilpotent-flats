import OffsetCore
import Dir528x2

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part528x2b0 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x2b0 : table 528 (((values j528x2).drop 0).take 8) = part528x2b0 := by decide +kernel
#print axioms check_part528x2b0
def part528x2b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x2b1 : table 528 (((values j528x2).drop 8).take 8) = part528x2b1 := by decide +kernel
#print axioms check_part528x2b1
def part528x2b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x2b2 : table 528 (((values j528x2).drop 16).take 8) = part528x2b2 := by decide +kernel
#print axioms check_part528x2b2
def part528x2b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x2b3 : table 528 (((values j528x2).drop 24).take 8) = part528x2b3 := by decide +kernel
#print axioms check_part528x2b3
def part528x2b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x2b4 : table 528 (((values j528x2).drop 32).take 8) = part528x2b4 := by decide +kernel
#print axioms check_part528x2b4
def part528x2b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x2b5 : table 528 (((values j528x2).drop 40).take 8) = part528x2b5 := by decide +kernel
#print axioms check_part528x2b5
def part528x2b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part528x2b6 : table 528 (((values j528x2).drop 48).take 8) = part528x2b6 := by decide +kernel
#print axioms check_part528x2b6
theorem size528x2 : (values j528x2).length = 53 := by decide +kernel
#print axioms size528x2
end Five.Test.Offsets
