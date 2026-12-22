import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

-- Shorter proof (the first solve keeps its credit).
-- 32 | 1 + f i and the odd part is coprime to 32, so 32 f(i+1) <= 1 + f i; with f >= 3 this gives 31 f(i+1) < f i, then induct.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2.H1 := by
  intro L f h3 h
  have k : ∀ i < L, 32 * f (i + 1) ≤ 1 + f i := by
    intro i hi
    obtain ⟨d, e⟩ := h i hi
    rw [← e]
    have m := Nat.ordProj_mul_ordCompl_eq_self (1 + f i) 2
    obtain ⟨t, ht⟩ := ((Nat.coprime_ordCompl Nat.prime_two (by omega)).pow_left 5).dvd_of_dvd_mul_right (m ▸ d : 2 ^ 5 ∣ _)
    have : 0 < t := by have := Nat.two_pow_pos ((1 + f i).factorization 2); rw [ht] at this; omega
    nlinarith
  refine ⟨?_, fun i hi => by have := k i hi; have := h3 (i + 1) hi; omega⟩
  induction L with
  | zero => simp
  | succ L ih =>
    have := k L (by omega)
    have := h3 (L + 1) le_rfl
    calc 31 ^ (L + 1) * f (L + 1) = 31 ^ L * (31 * f (L + 1)) := by ring
      _ ≤ 31 ^ L * f L := Nat.mul_le_mul_left _ (by omega)
      _ ≤ f 0 := ih (fun i hi => h3 i (by omega)) (fun i hi => h i (by omega)) (fun i hi => k i (by omega))
