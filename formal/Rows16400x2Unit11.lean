import OffsetCore
import Dir16400x2

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x2b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b7 : table 16400 (((values j16400x2).drop 56).take 8) = part16400x2b7 := by decide +kernel
#print axioms check_part16400x2b7
def part16400x2b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b8 : table 16400 (((values j16400x2).drop 64).take 8) = part16400x2b8 := by decide +kernel
#print axioms check_part16400x2b8
def part16400x2b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b9 : table 16400 (((values j16400x2).drop 72).take 8) = part16400x2b9 := by decide +kernel
#print axioms check_part16400x2b9
def part16400x2b10 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b10 : table 16400 (((values j16400x2).drop 80).take 8) = part16400x2b10 := by decide +kernel
#print axioms check_part16400x2b10
end Five.Test.Offsets
