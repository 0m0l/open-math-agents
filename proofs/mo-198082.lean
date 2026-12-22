import OMAStatements.S_mo_198082
import Mathlib

/-! Diminishing returns bounds the gain from adjoining any finite set by its
cardinality times the greedy marginal. Iterating the resulting one-step
estimate gives the finite-budget guarantee, for any starting set. -/

private theorem union_gain {X : Type} [DecidableEq X] (f : Finset X → ℝ)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B,
      f (insert x B) - f B ≤ f (insert x A) - f A)
    (A : Finset X) (d : ℝ) (hd : 0 ≤ d)
    (best : ∀ x, f (insert x A) - f A ≤ d) (T : Finset X) :
    f (A ∪ T) ≤ f A + (T.card : ℝ)*d := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have h : f (insert x (A ∪ T)) - f (A ∪ T) ≤ d := by
      by_cases hm : x ∈ A ∪ T
      · simpa [Finset.insert_eq_of_mem hm] using hd
      · exact (dr A (A ∪ T) Finset.subset_union_left x hm).trans (best x)
    rw [Finset.union_insert, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have coef : 0 ≤ 1-1/(k:ℝ) := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact sub_nonneg.mpr ((div_le_one kp).mpr h)
  have decrease (i : ℕ) : f O - f (S (i+1)) ≤
      (1 - 1/(k:ℝ))*(f O - f (S i)) := by
    let d := f (S (i+1)) - f (S i)
    have dh : 0 ≤ d := by
      apply sub_nonneg.mpr
      apply mf
      rw [step i]
      exact Finset.subset_insert _ _
    have gain := union_gain f dr (S i) d dh (best i) O
    have fo : f O ≤ f (S i ∪ O) := mf Finset.subset_union_right
    have card : (O.card:ℝ) ≤ k := by exact_mod_cast hc
    have scaled := mul_le_mul_of_nonneg_right card dh
    have normgap : (f O - f (S i)) / k ≤ d :=
      (div_le_iff₀ kp).mpr (by linarith)
    dsimp [d] at normgap
    rw [sub_mul,one_mul,one_div_mul_eq_div]
    linarith only [normgap]
  have bound (i : ℕ) : f O - f (S i) ≤ (1 - 1/(k:ℝ))^i * (f O - f (S 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := (decrease i).trans (mul_le_mul_of_nonneg_left ih coef)
      simpa [pow_succ',mul_assoc] using h
  refine ⟨bound,?_⟩
  intro zero
  have h := bound k
  rw [zero,sub_zero] at h
  linarith
