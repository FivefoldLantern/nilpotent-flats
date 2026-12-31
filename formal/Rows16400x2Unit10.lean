import OffsetCore
import Dir16400x2

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x2b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b3 : table 16400 (((values j16400x2).drop 24).take 8) = part16400x2b3 := by decide +kernel
#print axioms check_part16400x2b3
def part16400x2b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b4 : table 16400 (((values j16400x2).drop 32).take 8) = part16400x2b4 := by decide +kernel
#print axioms check_part16400x2b4
def part16400x2b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b5 : table 16400 (((values j16400x2).drop 40).take 8) = part16400x2b5 := by decide +kernel
#print axioms check_part16400x2b5
def part16400x2b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x2b6 : table 16400 (((values j16400x2).drop 48).take 8) = part16400x2b6 := by decide +kernel
#print axioms check_part16400x2b6
end Five.Test.Offsets
