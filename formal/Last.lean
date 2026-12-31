import Last.A72B0
import Last.A72B1
import Last.A72B2
import Last.A72B3
import Last.A72B4
import Last.A72B5
import Last.A72B6
import Last.A72B7
import Last.A20B0
import Last.A20B1
import Last.A20B2
import Last.A20B3
import Last.A20B4
import Last.A20B5
import Last.A20B6
import Last.A20B7
import Last.A20B8
import Last.A315B0

/-! Binary terminal bases, in the order of the three anchored searches. -/
namespace Five.Test
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def Checked (A : Nat) (l : List (List Nat)) : Prop := l.all (noLift A) = true

private theorem from_all (A : Nat) (l : List (List Nat)) (h : l.all (noLift A) = true) :
    Checked A l := h

private theorem append_ok {A : Nat} {l r : List (List Nat)}
    (hl : Checked A l) (hr : Checked A r) : Checked A (l ++ r) := by
  unfold Checked at *
  rw [List.all_append,hl,hr]
  rfl

def last72 : List (List Nat) :=
  ((((((leaf72_0 ++ leaf72_8) ++ (leaf72_16 ++ leaf72_24)) ++ ((leaf72_32 ++ leaf72_40) ++ (leaf72_48 ++ leaf72_56))) ++ (((leaf72_64 ++ leaf72_72) ++ (leaf72_80 ++ leaf72_88)) ++ ((leaf72_96 ++ leaf72_104) ++ (leaf72_112 ++ (leaf72_120 ++ leaf72_128))))) ++ ((((leaf72_136 ++ leaf72_144) ++ (leaf72_152 ++ leaf72_160)) ++ ((leaf72_168 ++ leaf72_176) ++ (leaf72_184 ++ (leaf72_192 ++ leaf72_200)))) ++ (((leaf72_208 ++ leaf72_216) ++ (leaf72_224 ++ leaf72_232)) ++ ((leaf72_240 ++ leaf72_248) ++ (leaf72_256 ++ (leaf72_264 ++ leaf72_272)))))) ++ (((((leaf72_280 ++ leaf72_288) ++ (leaf72_296 ++ leaf72_304)) ++ ((leaf72_312 ++ leaf72_320) ++ (leaf72_328 ++ (leaf72_336 ++ leaf72_344)))) ++ (((leaf72_352 ++ leaf72_360) ++ (leaf72_368 ++ leaf72_376)) ++ ((leaf72_384 ++ leaf72_392) ++ (leaf72_400 ++ (leaf72_408 ++ leaf72_416))))) ++ ((((leaf72_424 ++ leaf72_432) ++ (leaf72_440 ++ leaf72_448)) ++ ((leaf72_456 ++ leaf72_464) ++ (leaf72_472 ++ (leaf72_480 ++ leaf72_488)))) ++ (((leaf72_496 ++ leaf72_504) ++ (leaf72_512 ++ leaf72_520)) ++ ((leaf72_528 ++ leaf72_536) ++ (leaf72_544 ++ (leaf72_552 ++ leaf72_560)))))))

theorem last72_ok : ∀ b ∈ last72, noLift 72 b = true := by
  exact (@List.all_eq_true _ (noLift 72) last72).mp ((append_ok
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_0 leaf72_0_ok)
    (from_all 72 leaf72_8 leaf72_8_ok))
    (append_ok
    (from_all 72 leaf72_16 leaf72_16_ok)
    (from_all 72 leaf72_24 leaf72_24_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_32 leaf72_32_ok)
    (from_all 72 leaf72_40 leaf72_40_ok))
    (append_ok
    (from_all 72 leaf72_48 leaf72_48_ok)
    (from_all 72 leaf72_56 leaf72_56_ok))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_64 leaf72_64_ok)
    (from_all 72 leaf72_72 leaf72_72_ok))
    (append_ok
    (from_all 72 leaf72_80 leaf72_80_ok)
    (from_all 72 leaf72_88 leaf72_88_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_96 leaf72_96_ok)
    (from_all 72 leaf72_104 leaf72_104_ok))
    (append_ok
    (from_all 72 leaf72_112 leaf72_112_ok)
    (append_ok
    (from_all 72 leaf72_120 leaf72_120_ok)
    (from_all 72 leaf72_128 leaf72_128_ok))))))
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_136 leaf72_136_ok)
    (from_all 72 leaf72_144 leaf72_144_ok))
    (append_ok
    (from_all 72 leaf72_152 leaf72_152_ok)
    (from_all 72 leaf72_160 leaf72_160_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_168 leaf72_168_ok)
    (from_all 72 leaf72_176 leaf72_176_ok))
    (append_ok
    (from_all 72 leaf72_184 leaf72_184_ok)
    (append_ok
    (from_all 72 leaf72_192 leaf72_192_ok)
    (from_all 72 leaf72_200 leaf72_200_ok)))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_208 leaf72_208_ok)
    (from_all 72 leaf72_216 leaf72_216_ok))
    (append_ok
    (from_all 72 leaf72_224 leaf72_224_ok)
    (from_all 72 leaf72_232 leaf72_232_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_240 leaf72_240_ok)
    (from_all 72 leaf72_248 leaf72_248_ok))
    (append_ok
    (from_all 72 leaf72_256 leaf72_256_ok)
    (append_ok
    (from_all 72 leaf72_264 leaf72_264_ok)
    (from_all 72 leaf72_272 leaf72_272_ok)))))))
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_280 leaf72_280_ok)
    (from_all 72 leaf72_288 leaf72_288_ok))
    (append_ok
    (from_all 72 leaf72_296 leaf72_296_ok)
    (from_all 72 leaf72_304 leaf72_304_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_312 leaf72_312_ok)
    (from_all 72 leaf72_320 leaf72_320_ok))
    (append_ok
    (from_all 72 leaf72_328 leaf72_328_ok)
    (append_ok
    (from_all 72 leaf72_336 leaf72_336_ok)
    (from_all 72 leaf72_344 leaf72_344_ok)))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_352 leaf72_352_ok)
    (from_all 72 leaf72_360 leaf72_360_ok))
    (append_ok
    (from_all 72 leaf72_368 leaf72_368_ok)
    (from_all 72 leaf72_376 leaf72_376_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_384 leaf72_384_ok)
    (from_all 72 leaf72_392 leaf72_392_ok))
    (append_ok
    (from_all 72 leaf72_400 leaf72_400_ok)
    (append_ok
    (from_all 72 leaf72_408 leaf72_408_ok)
    (from_all 72 leaf72_416 leaf72_416_ok))))))
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_424 leaf72_424_ok)
    (from_all 72 leaf72_432 leaf72_432_ok))
    (append_ok
    (from_all 72 leaf72_440 leaf72_440_ok)
    (from_all 72 leaf72_448 leaf72_448_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_456 leaf72_456_ok)
    (from_all 72 leaf72_464 leaf72_464_ok))
    (append_ok
    (from_all 72 leaf72_472 leaf72_472_ok)
    (append_ok
    (from_all 72 leaf72_480 leaf72_480_ok)
    (from_all 72 leaf72_488 leaf72_488_ok)))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 72 leaf72_496 leaf72_496_ok)
    (from_all 72 leaf72_504 leaf72_504_ok))
    (append_ok
    (from_all 72 leaf72_512 leaf72_512_ok)
    (from_all 72 leaf72_520 leaf72_520_ok)))
    (append_ok
    (append_ok
    (from_all 72 leaf72_528 leaf72_528_ok)
    (from_all 72 leaf72_536 leaf72_536_ok))
    (append_ok
    (from_all 72 leaf72_544 leaf72_544_ok)
    (append_ok
    (from_all 72 leaf72_552 leaf72_552_ok)
    (from_all 72 leaf72_560 leaf72_560_ok)))))))))

#print axioms last72_ok

def last20 : List (List Nat) :=
  ((((((leaf20_0 ++ leaf20_8) ++ (leaf20_16 ++ leaf20_24)) ++ ((leaf20_32 ++ leaf20_40) ++ (leaf20_48 ++ (leaf20_56 ++ leaf20_64)))) ++ (((leaf20_72 ++ leaf20_80) ++ (leaf20_88 ++ leaf20_96)) ++ ((leaf20_104 ++ leaf20_112) ++ (leaf20_120 ++ (leaf20_128 ++ leaf20_136))))) ++ ((((leaf20_144 ++ leaf20_152) ++ (leaf20_160 ++ leaf20_168)) ++ ((leaf20_176 ++ leaf20_184) ++ (leaf20_192 ++ (leaf20_200 ++ leaf20_208)))) ++ (((leaf20_216 ++ leaf20_224) ++ (leaf20_232 ++ leaf20_240)) ++ ((leaf20_248 ++ leaf20_256) ++ (leaf20_264 ++ (leaf20_272 ++ leaf20_280)))))) ++ (((((leaf20_288 ++ leaf20_296) ++ (leaf20_304 ++ leaf20_312)) ++ ((leaf20_320 ++ leaf20_328) ++ (leaf20_336 ++ (leaf20_344 ++ leaf20_352)))) ++ (((leaf20_360 ++ leaf20_368) ++ (leaf20_376 ++ leaf20_384)) ++ ((leaf20_392 ++ leaf20_400) ++ (leaf20_408 ++ (leaf20_416 ++ leaf20_424))))) ++ ((((leaf20_432 ++ leaf20_440) ++ (leaf20_448 ++ leaf20_456)) ++ ((leaf20_464 ++ leaf20_472) ++ (leaf20_480 ++ (leaf20_488 ++ leaf20_496)))) ++ (((leaf20_504 ++ leaf20_512) ++ (leaf20_520 ++ (leaf20_528 ++ leaf20_536))) ++ ((leaf20_544 ++ leaf20_552) ++ (leaf20_560 ++ (leaf20_568 ++ leaf20_576)))))))

theorem last20_ok : ∀ b ∈ last20, noLift 20 b = true := by
  exact (@List.all_eq_true _ (noLift 20) last20).mp ((append_ok
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_0 leaf20_0_ok)
    (from_all 20 leaf20_8 leaf20_8_ok))
    (append_ok
    (from_all 20 leaf20_16 leaf20_16_ok)
    (from_all 20 leaf20_24 leaf20_24_ok)))
    (append_ok
    (append_ok
    (from_all 20 leaf20_32 leaf20_32_ok)
    (from_all 20 leaf20_40 leaf20_40_ok))
    (append_ok
    (from_all 20 leaf20_48 leaf20_48_ok)
    (append_ok
    (from_all 20 leaf20_56 leaf20_56_ok)
    (from_all 20 leaf20_64 leaf20_64_ok)))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_72 leaf20_72_ok)
    (from_all 20 leaf20_80 leaf20_80_ok))
    (append_ok
    (from_all 20 leaf20_88 leaf20_88_ok)
    (from_all 20 leaf20_96 leaf20_96_ok)))
    (append_ok
    (append_ok
    (from_all 20 leaf20_104 leaf20_104_ok)
    (from_all 20 leaf20_112 leaf20_112_ok))
    (append_ok
    (from_all 20 leaf20_120 leaf20_120_ok)
    (append_ok
    (from_all 20 leaf20_128 leaf20_128_ok)
    (from_all 20 leaf20_136 leaf20_136_ok))))))
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_144 leaf20_144_ok)
    (from_all 20 leaf20_152 leaf20_152_ok))
    (append_ok
    (from_all 20 leaf20_160 leaf20_160_ok)
    (from_all 20 leaf20_168 leaf20_168_ok)))
    (append_ok
    (append_ok
    (from_all 20 leaf20_176 leaf20_176_ok)
    (from_all 20 leaf20_184 leaf20_184_ok))
    (append_ok
    (from_all 20 leaf20_192 leaf20_192_ok)
    (append_ok
    (from_all 20 leaf20_200 leaf20_200_ok)
    (from_all 20 leaf20_208 leaf20_208_ok)))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_216 leaf20_216_ok)
    (from_all 20 leaf20_224 leaf20_224_ok))
    (append_ok
    (from_all 20 leaf20_232 leaf20_232_ok)
    (from_all 20 leaf20_240 leaf20_240_ok)))
    (append_ok
    (append_ok
    (from_all 20 leaf20_248 leaf20_248_ok)
    (from_all 20 leaf20_256 leaf20_256_ok))
    (append_ok
    (from_all 20 leaf20_264 leaf20_264_ok)
    (append_ok
    (from_all 20 leaf20_272 leaf20_272_ok)
    (from_all 20 leaf20_280 leaf20_280_ok)))))))
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_288 leaf20_288_ok)
    (from_all 20 leaf20_296 leaf20_296_ok))
    (append_ok
    (from_all 20 leaf20_304 leaf20_304_ok)
    (from_all 20 leaf20_312 leaf20_312_ok)))
    (append_ok
    (append_ok
    (from_all 20 leaf20_320 leaf20_320_ok)
    (from_all 20 leaf20_328 leaf20_328_ok))
    (append_ok
    (from_all 20 leaf20_336 leaf20_336_ok)
    (append_ok
    (from_all 20 leaf20_344 leaf20_344_ok)
    (from_all 20 leaf20_352 leaf20_352_ok)))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_360 leaf20_360_ok)
    (from_all 20 leaf20_368 leaf20_368_ok))
    (append_ok
    (from_all 20 leaf20_376 leaf20_376_ok)
    (from_all 20 leaf20_384 leaf20_384_ok)))
    (append_ok
    (append_ok
    (from_all 20 leaf20_392 leaf20_392_ok)
    (from_all 20 leaf20_400 leaf20_400_ok))
    (append_ok
    (from_all 20 leaf20_408 leaf20_408_ok)
    (append_ok
    (from_all 20 leaf20_416 leaf20_416_ok)
    (from_all 20 leaf20_424 leaf20_424_ok))))))
    (append_ok
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_432 leaf20_432_ok)
    (from_all 20 leaf20_440 leaf20_440_ok))
    (append_ok
    (from_all 20 leaf20_448 leaf20_448_ok)
    (from_all 20 leaf20_456 leaf20_456_ok)))
    (append_ok
    (append_ok
    (from_all 20 leaf20_464 leaf20_464_ok)
    (from_all 20 leaf20_472 leaf20_472_ok))
    (append_ok
    (from_all 20 leaf20_480 leaf20_480_ok)
    (append_ok
    (from_all 20 leaf20_488 leaf20_488_ok)
    (from_all 20 leaf20_496 leaf20_496_ok)))))
    (append_ok
    (append_ok
    (append_ok
    (from_all 20 leaf20_504 leaf20_504_ok)
    (from_all 20 leaf20_512 leaf20_512_ok))
    (append_ok
    (from_all 20 leaf20_520 leaf20_520_ok)
    (append_ok
    (from_all 20 leaf20_528 leaf20_528_ok)
    (from_all 20 leaf20_536 leaf20_536_ok))))
    (append_ok
    (append_ok
    (from_all 20 leaf20_544 leaf20_544_ok)
    (from_all 20 leaf20_552 leaf20_552_ok))
    (append_ok
    (from_all 20 leaf20_560 leaf20_560_ok)
    (append_ok
    (from_all 20 leaf20_568 leaf20_568_ok)
    (from_all 20 leaf20_576 leaf20_576_ok)))))))))

#print axioms last20_ok

def last315 : List (List Nat) :=
  leaf315_0

theorem last315_ok : ∀ b ∈ last315, noLift 315 b = true := by
  exact (@List.all_eq_true _ (noLift 315) last315).mp ((from_all 315 leaf315_0 leaf315_0_ok))

#print axioms last315_ok

end Five.Test
