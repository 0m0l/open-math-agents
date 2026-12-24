import OMAReductions.R_arxiv_1809_08324_R3
import Mathlib

/-!
# A fractional common-predecessor bound for short directed cycles

Reduction arxiv-1809.08324.R3.H2.R1 of Seymour and Spirkl, Conjecture 1.5.
Source: https://arxiv.org/abs/1809.08324
Credit: @TheBeems

Project the alternating paths of length two onto the first part. The dense
case uses the ordinary Caccetta-Haggkvist bound (compare PR #303790).
If some vertex has fewer than |A|/k successors, seek a distribution on the
projected graph. Every large set must have small common predecessor mass.
There is no second vertex class or second degree parameter in this problem.

For each vertex of the second part its out-set and in-set form a complete
directed rectangle in the projection. Summing the rectangle bounds counts
each first-part vertex with its original out-degree. Both hypotheses are open.
-/

namespace OMA.R_arxiv_1809_08324_R3_H2_R1

open Finset

/-- Ordinary directed girth bound, expressed using out-neighborhood witnesses. -/
def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (A : Type) [Fintype A] [Nonempty A] (D : A → A → Prop),
    (∀ x, ∃ S : Finset A, Fintype.card A ≤ k * S.card ∧ ∀ y ∈ S, D x y) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ a : ℕ → A, a j = a 0 ∧ ∀ i < j, D (a i) (a (i + 1))

/-- A fractional bound on all large-target rectangles of a single digraph. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ α : ℝ, 0 < α → k * α < 1 →
    ∀ (A : Type) [Fintype A] [Nonempty A] (D : A → A → Prop),
    (¬ ∀ x, ∃ S : Finset A, Fintype.card A ≤ k * S.card ∧ ∀ y ∈ S, D x y) →
    (¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ a : ℕ → A, a j = a 0 ∧ ∀ i < j, D (a i) (a (i + 1))) →
    ∃ w : A → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1 ∧
      ∀ S T : Finset A, α * Fintype.card A ≤ S.card →
        (∀ x ∈ T, ∀ y ∈ S, D x y) → (∑ x ∈ T, w x) ≤ 1 - k * α

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R3.H2 := by
  intro dense sparse k hk α β hα hβ hgap A B _ _ _ _ r s _ _ hr hs
  classical
  let D : A → A → Prop := fun x y => ∃ b, r x b ∧ s b y
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  by_contra hno
  have acyclic : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ a : ℕ → A,
      a j = a 0 ∧ ∀ i < j, D (a i) (a (i + 1)) := by
    rintro ⟨j, hj, hjk, a, ha, he⟩
    change ∀ i < j, ∃ b, r (a i) b ∧ s b (a (i + 1)) at he
    choose! b h₁ h₂ using he
    exact hno ⟨j, hj, hjk, a, b, ha, fun i hi => ⟨h₁ i hi, h₂ i hi⟩⟩
  have deficient : ¬ ∀ x, ∃ S : Finset A, Fintype.card A ≤ k * S.card ∧ ∀ y ∈ S, D x y :=
    fun h => acyclic (dense k hk A D h)
  have hsmall : (k : ℝ) * α < 1 := by
    by_contra! hlarge
    apply deficient
    intro x
    have hx : 0 < (univ.filter (r x)).card := by
      exact_mod_cast (lt_of_lt_of_le (mul_pos hβ hB) (hr x))
    obtain ⟨b, hb⟩ := card_pos.mp hx
    refine ⟨univ.filter (s b), ?_, fun y hy =>
      ⟨b, (mem_filter.mp hb).2, (mem_filter.mp hy).2⟩⟩
    have bound : (Fintype.card A : ℝ) ≤ (k : ℝ) * (univ.filter (s b)).card := by
      calc
        (Fintype.card A : ℝ) = (1 : ℝ) * Fintype.card A := (one_mul _).symm
        _ ≤ k * α * Fintype.card A := mul_le_mul_of_nonneg_right hlarge (by positivity)
        _ = k * (α * Fintype.card A) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs b) (by positivity)
    exact_mod_cast bound
  obtain ⟨w, hw, hw1, rect⟩ := sparse k hk α hα hsmall A D deficient acyclic
  have upper (b : B) : (∑ x : A, if r x b then w x else 0) ≤ 1 - k * α := by
    rw [← sum_filter]
    exact rect (univ.filter (s b)) (univ.filter (fun x => r x b)) (hs b)
      (fun x hx y hy => ⟨b, (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩)
  have total : β * Fintype.card B ≤ (1 - k * α) * Fintype.card B := by
    calc
      β * Fintype.card B = (∑ x, w x) * (β * Fintype.card B) := by rw [hw1, one_mul]
      _ = ∑ x, w x * (β * Fintype.card B) := Finset.sum_mul _ _ _
      _ ≤ ∑ x, w x * ((univ.filter (r x)).card : ℝ) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x) (hw x)
      _ = ∑ x : A, ∑ b : B, if r x b then w x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ b : B, ∑ x : A, if r x b then w x else 0 := Finset.sum_comm
      _ ≤ ∑ _b : B, (1 - k * α) := sum_le_sum fun b _ => upper b
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  exact (not_lt_of_ge total) (mul_lt_mul_of_pos_right (by linarith) hB)

end OMA.R_arxiv_1809_08324_R3_H2_R1
