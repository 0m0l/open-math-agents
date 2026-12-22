import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib

/-!
Lucas: `choose (2k) k ≡ choose (2k % p) (k % p) * choose (2k / p) (k / p) [MOD p]` with
`k = p * q + i`, so `k % p = i` and `k / p = q`.
* If `2 * i < p`: `2k % p = 2i`, `2k / p = 2q`, and the factor `choose (2q) q` is divisible by `p`.
* If `p ≤ 2 * i`: `2k % p = 2i - p < i`, so the factor `choose (2i - p) i` is `0`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H2 := by
  intro p q i hp hi hq
  haveI := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  rw [Nat.centralBinom_eq_two_mul_choose] at hq ⊢
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * (p * q + i)) (k := p * q + i) (p := p)
  have e0 : p * q + i = i + p * q := by ring
  have hkmod : (p * q + i) % p = i := by
    rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hkdiv : (p * q + i) / p = q := by
    rw [e0, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hi, zero_add]
  rw [hkmod, hkdiv] at hL
  apply (Nat.modEq_zero_iff_dvd).1
  refine hL.trans ((Nat.modEq_zero_iff_dvd).2 ?_)
  by_cases h2 : 2 * i < p
  · have e : 2 * (p * q + i) = 2 * i + p * (2 * q) := by ring
    have hn1 : 2 * (p * q + i) % p = 2 * i := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    have hn2 : 2 * (p * q + i) / p = 2 * q := by
      rw [e, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt h2, zero_add]
    rw [hn1, hn2]
    exact Dvd.dvd.mul_left hq _
  · obtain ⟨d, hd⟩ : ∃ d, 2 * i = p + d := ⟨2 * i - p, by omega⟩
    have e : 2 * (p * q + i) = d + p * (2 * q + 1) := by
      rw [Nat.mul_add, hd]
      ring
    have hn1 : 2 * (p * q + i) % p = d := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hn1, Nat.choose_eq_zero_of_lt (by omega : d < i), zero_mul]
    exact dvd_zero p
