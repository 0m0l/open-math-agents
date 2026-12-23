import OMAStatements.S_mo_406409
import Mathlib

open scoped BigOperators InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_406409.main := by
  classical
  intro n X v lam t hX hv ht _ he
  let a := fun i => |⟪v, X i⟫_ℝ|
  let s : Finset (Fin n) := Finset.univ.filter fun i => t ≤ a i
  have hs (i : Fin n) : i ∈ s ↔ t ≤ a i := by simp [s]
  have ha (i : Fin n) : a i ≤ 1 := by simpa [a, hv, hX] using abs_real_inner_le_norm v (X i)
  have hsum := congrArg (fun w => ⟪v, w⟫_ℝ) he
  have H : ∑ i, a i ^ 2 = lam := by
    simpa [a, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, sq_abs, pow_two] using hsum
  refine ⟨s.card, ?_, ?_, ?_⟩
  · change s.card = Set.ncard {i | t ≤ a i}
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext i
    simp [s, a]
  · calc
      t ^ 2 * (s.card : ℝ) = ∑ i ∈ s, t ^ 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_le_sum fun i hi => pow_le_pow_left₀ ht ((hs i).1 hi) 2
      _ ≤ ∑ i, a i ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      _ = lam := H
  · have hc := Finset.card_add_card_compl s
    have hc' : (sᶜ.card : ℝ) + s.card = n := by exact_mod_cast (by simpa [Nat.add_comm] using hc : sᶜ.card + s.card = n)
    rw [← H, ← Finset.sum_add_sum_compl s]
    calc
      _ ≤ (∑ i ∈ s, (1 : ℝ)) + ∑ i ∈ sᶜ, t ^ 2 := by
        apply add_le_add <;> apply Finset.sum_le_sum
        · intro i _; simpa using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
        · intro i hi; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt (lt_of_not_ge (fun h => (Finset.mem_compl.mp hi) ((hs i).2 h)))) 2
      _ = _ := by simp; rw [show (n : ℝ) - s.card = sᶜ.card by linarith]; ring
