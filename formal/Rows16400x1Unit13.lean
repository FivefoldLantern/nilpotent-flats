import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b17 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b17 : table 16400 (((values j16400x1).drop 136).take 8) = part16400x1b17 := by decide +kernel
#print axioms check_part16400x1b17
def part16400x1b18 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b18 : table 16400 (((values j16400x1).drop 144).take 8) = part16400x1b18 := by decide +kernel
#print axioms check_part16400x1b18
def part16400x1b19 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b19 : table 16400 (((values j16400x1).drop 152).take 8) = part16400x1b19 := by decide +kernel
#print axioms check_part16400x1b19
def part16400x1b20 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b20 : table 16400 (((values j16400x1).drop 160).take 8) = part16400x1b20 := by decide +kernel
#print axioms check_part16400x1b20
end Five.Test.Offsets
