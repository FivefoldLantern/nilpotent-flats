import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b34 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b34 : table 16400 (((values j16400x1).drop 272).take 8) = part16400x1b34 := by decide +kernel
#print axioms check_part16400x1b34
def part16400x1b35 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b35 : table 16400 (((values j16400x1).drop 280).take 8) = part16400x1b35 := by decide +kernel
#print axioms check_part16400x1b35
def part16400x1b36 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b36 : table 16400 (((values j16400x1).drop 288).take 8) = part16400x1b36 := by decide +kernel
#print axioms check_part16400x1b36
def part16400x1b37 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b37 : table 16400 (((values j16400x1).drop 296).take 8) = part16400x1b37 := by decide +kernel
#print axioms check_part16400x1b37
end Five.Test.Offsets
