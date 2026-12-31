import Rows16400x1Unit0
import Rows16400x1Unit1
import Rows16400x1Unit2
import Rows16400x1Unit3
import Rows16400x1Unit4
import Rows16400x1Unit5
import Rows16400x1Unit6
import Rows16400x1Unit7
import Rows16400x1Unit8
import Rows16400x1Unit9
import Rows16400x1Unit10
import Rows16400x1Unit11
import Rows16400x1Unit12
import Rows16400x1Unit13
import Rows16400x1Unit14
import Rows16400x1Unit15
import Rows16400x1Unit16
import Rows16400x1Unit17
import Rows16400x1Unit18
import Rows16400x1Unit19
import Rows16400x1Unit20
import Rows16400x1Unit21
import Rows16400x1Unit22
import Rows16400x1Unit23
import Rows16400x1Unit24
import Rows16400x1Unit25
import Rows16400x1Unit26
import Rows16400x1Unit27
import Rows16400x1Unit28
import Rows16400x1Unit29
import Rows16400x1Unit30
import Rows16400x1Unit31
import Rows16400x1Unit32
import Rows16400x1Unit33
import Rows16400x1Unit34
import Rows16400x1Unit35
import Rows16400x1Unit36
import Rows16400x1Unit37
import Rows16400x1Unit38
import Rows16400x1Unit39
import Rows16400x1Unit40
import Rows16400x1Unit41
import Rows16400x1Unit42
import Rows16400x1Unit43
import Rows16400x1Unit44
import Rows16400x1Unit45

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b44 : List Result := [(0,0,0),(0,0,0),(192,24,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b44 : ((List.range 12).map fun t => [cell16400x1b44i0, cell16400x1b44i1, cell16400x1b44i2, cell16400x1b44i3, cell16400x1b44i4, cell16400x1b44i5, cell16400x1b44i6, cell16400x1b44i7].foldl (fun acc v => plus acc (v[t]?.getD (0,0,0))) (0,0,0)) = part16400x1b44 := by decide +kernel
#print axioms check_part16400x1b44
end Five.Test.Offsets
