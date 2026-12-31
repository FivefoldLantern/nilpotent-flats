import Lifts

namespace Five.Test
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def leaf315_0 : List (List Nat) := [
  [177, 4560, 16364, 18657],
  [1636, 6068, 16221, 18657],
  [1726, 5998, 16221, 18657],
  [1925, 5717, 16221, 18657],
  [2030, 5694, 16221, 18657]]
theorem leaf315_0_ok : leaf315_0.all (noLift 315) = true := by decide +kernel

end Five.Test
