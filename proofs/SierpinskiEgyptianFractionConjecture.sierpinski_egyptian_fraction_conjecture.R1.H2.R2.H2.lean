import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2
import Mathlib

/- The eleven denominator families come from the merged polynomial certificates in
`SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1.H2`.
Each identity below checks directly in the natural numbers. -/
open SierpinskiEgyptianFractionConjecture
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2.H2 := by
  intro p hp h180 hbig _ _ h7 h13 _ _ _ _ _ _ _ _
  have h1260 : p % 1260 = 1 := by omega
  let k := p / 1260
  let t := k / 13
  have hlt : k % 13 < 13 := Nat.mod_lt _ (by decide)
  have hform : p = 16380 * t + 1260 * (k % 13) + 1 := by dsimp [k,t]; omega
  interval_cases hj : k % 13
  · exact False.elim (h13 (by omega))
  · have hd : 13 ∣ p := by omega
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide : ¬ (13 : ℕ) = 1)
    omega
  · have he : p = 16380 * t + 2521 := by omega
    rw [he]
    apply decomposition_of_identity (x := (507 + 3276 * t)) (y := (98319 + 1274112 * t + 4127760 * t^2)) (z := (1278147 + 16563456 * t + 53660880 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 3781 := by omega
    rw [he]
    apply decomposition_of_identity (x := (776 + 3360 * t)) (y := (1467028 + 12707520 * t + 27518400 * t^2)) (z := (30248 + 131040 * t)) <;> first | positivity | ring
  · have he : p = 16380 * t + 5041 := by omega
    rw [he]
    apply decomposition_of_identity (x := (45742034 + 297260964 * t + 482947920 * t^2)) (y := (1014 + 3276 * t)) (z := (176943 + 1146600 * t + 1857492 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 6301 := by omega
    rw [he]
    apply decomposition_of_identity (x := (389086750 + 2022926724 * t + 2629383120 * t^2)) (y := (1274 + 3276 * t)) (z := (116375 + 601776 * t + 777924 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 7561 := by omega
    rw [he]
    apply decomposition_of_identity (x := (388748815 + 1684352124 * t + 1824469920 * t^2)) (y := (1547 + 3276 * t)) (z := (67235 + 288036 * t + 308448 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 8821 := by omega
    rw [he]
    apply decomposition_of_identity (x := (1385020494 + 5143775364 * t + 4775818320 * t^2)) (y := (1768 + 3276 * t)) (z := (821304 + 3046932 * t + 2825928 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 10081 := by omega
    rw [he]
    apply decomposition_of_identity (x := (2024 + 3276 * t)) (y := (523204 + 1696926 * t + 1375920 * t^2)) (z := (10548839048 + 51353585052 * t + 83332594800 * t^2 + 45075139200 * t^3)) <;> first | positivity | ring
  · have he : p = 16380 * t + 11341 := by omega
    rw [he]
    apply decomposition_of_identity (x := (4475918447 + 12929287644 * t + 9336993120 * t^2)) (y := (2275 + 3276 * t)) (z := (758975 + 2189124 * t + 1578528 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 12601 := by omega
    rw [he]
    apply decomposition_of_identity (x := (2522 + 3276 * t)) (y := (3666891 + 9529758 * t + 6191640 * t^2)) (z := (95339166 + 247773708 * t + 160982640 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 13861 := by omega
    rw [he]
    apply decomposition_of_identity (x := (2651359802 + 6266395044 * t + 3702600720 * t^2)) (y := (2782 + 3276 * t)) (z := (787199 + 1857240 * t + 1095444 * t^2)) <;> first | positivity | ring
  · have he : p = 16380 * t + 15121 := by omega
    rw [he]
    apply decomposition_of_identity (x := (868852660 + 1882386324 * t + 1019556720 * t^2)) (y := (3042 + 3276 * t)) (z := (517140 + 1117116 * t + 603288 * t^2)) <;> first | positivity | ring
