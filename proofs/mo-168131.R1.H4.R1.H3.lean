import OMAReductions.R_mo_168131_R1_H4_R1

open Finset Polynomial

private theorem altTrace (l : ℕ) (s : ℕ → ℝ)
    (hp : ∀ i < l, 0 ≤ s i) (hm : Antitone s) (h0 : 0 ≤ s 0) :
    0 ≤ ∑ i ∈ range l, (-1 : ℝ)^i * s i ∧
    (∑ i ∈ range l, (-1 : ℝ)^i * s i) ≤ s 0 := by
  induction l generalizing s with
  | zero => simp [h0]
  | succ l ih =>
    cases l with
    | zero => simp [h0]
    | succ l =>
      have t := ih (fun i => s (i+1)) (fun i hi => hp _ (by omega))
        (fun i j h => hm (Nat.add_le_add_right h 1)) (hp 1 (by omega))
      change 0 ≤ ∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1) ∧
          (∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1)) ≤ s 1 at t
      have z : (∑ i ∈ range (l+1+1), (-1 : ℝ)^i * s i) =
          s 0 - (∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1)) := by
        rw [sum_range_succ',sub_eq_add_neg, ← sum_neg_distrib,add_comm]
        simp [pow_succ]
      rw [z]
      exact ⟨sub_nonneg.mpr (t.2.trans (hm (by decide))),sub_le_self _ t.1⟩

private theorem spinNext (l : ℕ) (v : ℕ → ℝ) :
    (∏ i ∈ range l, (X - C (v i))).nextCoeff = -∑ i ∈ range l, v i := by
  induction l with
  | zero => simp [Polynomial.nextCoeff]
  | succ l ih =>
    have h := monic_prod_of_monic (range l) (fun i => X - C (v i))
      (fun i _ => monic_X_sub_C _)
    rw [prod_range_succ, h.nextCoeff_mul (monic_X_sub_C _), ih,
      nextCoeff_X_sub_C,sum_range_succ]
    ring

theorem OMA.solution : OMA.R_mo_168131_R1_H4_R1.H3 := by
  intro l M s hp ho hm he
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff,he,spinNext l (fun i => (-1 : ℝ)^i * s i),neg_neg]
  by_cases h : l = 0
  · simp [h]
  obtain ⟨lo,hi⟩ := altTrace l s hp hm (hp 0 (by omega))
  exact ⟨lo,hi.trans ho⟩
