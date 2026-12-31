import Rows528x7Unit0
import Rows528x7Unit1
import Rows528x7Unit2
import Rows528x7Unit3
import Rows528x7Unit4
import Rows528x7Unit5
import Rows528x7Unit6
import Rows528x7Unit7
import Rows528x7Unit8
import Rows528x7Unit9
import Rows528x7Unit10
import Rows528x7Unit11
import Rows528x7Unit12
import Rows528x7Unit13
import Rows528x7Unit14

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
theorem size528x7 : (values j528x7).length = 187 := by decide +kernel
#print axioms size528x7
end Five.Test.Offsets
