import OMAReductions.R_oeis_a253179_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A253179
Compare the mass of the two half-blocks with their Haar difference,
averaging over dyadic scales. The second test involves only local
triangular convolutions of the coefficients; all previous terms cancel.
-/
namespace OMA.R_oeis_a253179_R1_H2_R1
open Finset OMA.S_oeis_a253179

def H1 : Prop :=
  let mass := fun q : ℕ =>
    (∑ i ∈ range q, ((S (2*q+i) : ℝ) + S (2*q+i+q))) / (q : ℝ)^2
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J ≥ K,
    |∑ j ∈ Ico J (2*J), mass (2^j)| < ε * J

def H2 : Prop :=
  let wave := fun q : ℕ =>
    |∑ i ∈ range q, ∑ l ∈ range q, (a (2*q+i+1+l) : ℝ)| / (q : ℝ)^2
  ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, ∃ J ≥ K,
    δ * J ≤ ∑ j ∈ Ico J (2*J), wave (2^j)

lemma short_window (x q : ℕ) :
    (∑ l ∈ range q, (a (x+1+l) : ℝ)) = (S (x+q) : ℝ) - S x := by
  induction q with
  | zero => simp
  | succ q ih =>
    have u : Icc 1 (x+(q+1)) = insert (x+q+1) (Icc 1 (x+q)) := by
      ext y
      simp only [mem_Icc,mem_insert]
      omega
    have e : S (x+(q+1)) = a (x+q+1) + S (x+q) := by
      unfold S
      rw [u,sum_insert (by simp)]
    rw [sum_range_succ,ih,e,show x+1+q=x+q+1 by omega]
    push_cast
    ring

lemma both_signs (h₁ : H1) (h₂ : H2) (N : ℕ) :
    (∃ n > N, S n < 0) ∧ (∃ n > N, 0 < S n) := by
  let mass := fun q : ℕ =>
    (∑ i ∈ range q, ((S (2*q+i) : ℝ) + S (2*q+i+q))) / (q : ℝ)^2
  let wave := fun q : ℕ =>
    |∑ i ∈ range q, ∑ l ∈ range q, (a (2*q+i+1+l) : ℝ)| / (q : ℝ)^2
  obtain ⟨δ,hδ,hw⟩ := h₂
  obtain ⟨K,hK⟩ := h₁ δ hδ
  obtain ⟨J,hJ,hu⟩ := hw (max K N)
  have hl : |∑ j ∈ Ico J (2*J), mass (2^j)| < δ * J := hK J (by omega)
  have cross (s : ℝ) (hs : s = 1 ∨ s = -1)
      (one : ∀ n > N, 0 ≤ s * (S n : ℝ)) : False := by
    have single (j : ℕ) (hj : j ∈ Ico J (2*J)) : wave (2^j) ≤ s * mass (2^j) := by
      let q : ℕ := 2^j
      have power (m : ℕ) : m < 2^m := by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ]; omega
      have hq : N < q := lt_of_le_of_lt
        (show N ≤ j from le_trans (by omega : N ≤ J) (mem_Ico.mp hj).1)
        (power j)
      change wave q ≤ s * mass q
      unfold wave mass
      rw [← mul_div_assoc,mul_sum]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro i _
      rw [short_window]
      have h := one (2*q+i) (by omega)
      have g := one (2*q+i+q) (by omega)
      apply abs_le.mpr
      rcases hs with rfl|rfl <;> constructor <;> linarith
    have le : (∑ j ∈ Ico J (2*J), wave (2^j)) ≤
        s * ∑ j ∈ Ico J (2*J), mass (2^j) := by
      rw [mul_sum]
      exact sum_le_sum single
    have absb := abs_lt.mp hl
    change δ * J ≤ ∑ j ∈ Ico J (2*J), wave (2^j) at hu
    rcases hs with rfl|rfl <;> linarith
  constructor
  · by_contra! h
    exact cross 1 (Or.inl rfl) fun n hn => by
      rw [one_mul]
      exact_mod_cast h n hn
  · by_contra! h
    apply cross (-1) (Or.inr rfl)
    intro n hn
    have := (Int.cast_nonpos.mpr (h n hn) : (S n : ℝ) ≤ 0)
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a253179_R1.H2 :=
  fun h₁ h₂ N => (both_signs h₁ h₂ N).1

end OMA.R_oeis_a253179_R1_H2_R1
