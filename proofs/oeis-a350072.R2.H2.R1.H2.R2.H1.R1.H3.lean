import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
open Finset

-- Only the linear and quadratic thresholds matter, irrespective of b.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
private theorem small : ∀ i : Fin 8, let t := i.val
    3 ≤ t → t.minFac = t → ∀ j : Fin 224, let P := j.val
    t ≤ P → P < t * 2^(t-2) → P.minFac = P →
    ∀ k : Fin 64, let s := 1+t*k.val
    P < s → s ≤ 2*P →
    let g := ∑ l ∈ range t, P^l
    t*s < g ∧ g % (s^2) ≠ 0 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro t P s a b ht hp _ ht3 ht7 htp hpu hps hsu hd ha _ he
  obtain ⟨k,hk⟩ := hd
  have h₁ : P < 224 ∧ k < 64 := by
    interval_cases t <;> norm_num at hpu <;> omega
  have hh := small ⟨t,by omega⟩ ht3 (Nat.prime_def_minFac.mp ht).2 ⟨P,h₁.1⟩ htp hpu
    (Nat.prime_def_minFac.mp hp).2 ⟨k,h₁.2⟩
  have hs : s = 1+t*k := by omega
  dsimp only at hh
  rw [← hs] at hh
  obtain ⟨hl,hr⟩ := hh hps hsu
  rw [he] at hl hr
  by_cases hb : b ≤ 1
  · have h := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < t by omega) ha)
      (Nat.pow_le_pow_right (show 0 < s by omega) hb)
    rw [pow_one,pow_one] at h
    exact hl.not_ge h
  · exact hr (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
      (pow_dvd_pow s (show 2 ≤ b by omega)) _))
