import Lifts

namespace Five.Test
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def leaf20_576 : List (List Nat) := [
  [582, 10016, 25158, 5478],
  [530, 10100, 25106, 5478],
  [4096, 13670, 30054, 530],
  [4096, 12566, 28950, 530],
  [4096, 12372, 28756, 530],
  [4096, 12288, 28672, 530],
  [4096, 12288, 28672, 582]]
theorem leaf20_576_ok : leaf20_576.all (noLift 20) = true := by decide +kernel

end Five.Test
