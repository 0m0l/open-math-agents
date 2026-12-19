import OMAReductions.R_arxiv_1809_08324_R2

-- Step arxiv-1809.08324.R2.H1: Double-counting proof of a 2-cycle when α + β > 1
-- Credit: @PhantasticUniverse

namespace Arxiv180908324R2H1

private theorem solve_H1 : OMA.R_arxiv_1809_08324_R2.H1 := by
  intro α β _ _ hsum A B _ _ _ _ r s _ _ hr hs
  by_contra hno
  push Not at hno
  have hpoint : ∀ a : A, ∀ b : B,
      (if r a b then (1 : ℝ) else 0) + (if s b a then (1 : ℝ) else 0) ≤ 1 := by
    intro a b
    by_cases h1 : r a b
    · have h2 : ¬ s b a := hno a b h1
      simp [h1, h2]
    · by_cases h2 : s b a <;> simp [h1, h2]
  have hupper : ∑ a : A, ∑ b : B, ((if r a b then (1 : ℝ) else 0) + (if s b a then (1 : ℝ) else 0)) ≤
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    calc ∑ a : A, ∑ b : B, ((if r a b then (1 : ℝ) else 0) + (if s b a then (1 : ℝ) else 0))
        ≤ ∑ _a : A, ∑ _b : B, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpoint a b
      _ = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by simp
  have hsum_r : (Fintype.card A : ℝ) * (β * (Fintype.card B : ℝ)) ≤
      ∑ a : A, ∑ b : B, (if r a b then (1 : ℝ) else 0) := by
    calc (Fintype.card A : ℝ) * (β * (Fintype.card B : ℝ))
        = ∑ _a : A, (β * (Fintype.card B : ℝ)) := by simp
      _ ≤ ∑ a : A, ((Finset.univ.filter (r a)).card : ℝ) :=
          Finset.sum_le_sum fun a _ => hr a
      _ = ∑ a : A, ∑ b : B, (if r a b then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_boole]
  have hsum_s : (Fintype.card B : ℝ) * (α * (Fintype.card A : ℝ)) ≤
      ∑ a : A, ∑ b : B, (if s b a then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    calc (Fintype.card B : ℝ) * (α * (Fintype.card A : ℝ))
        = ∑ _b : B, (α * (Fintype.card A : ℝ)) := by simp
      _ ≤ ∑ b : B, ((Finset.univ.filter (s b)).card : ℝ) :=
          Finset.sum_le_sum fun b _ => hs b
      _ = ∑ b : B, ∑ a : A, (if s b a then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_boole]
  have hsplit : ∑ a : A, ∑ b : B, ((if r a b then (1 : ℝ) else 0) + (if s b a then (1 : ℝ) else 0)) =
      (∑ a : A, ∑ b : B, (if r a b then (1 : ℝ) else 0)) +
      (∑ a : A, ∑ b : B, (if s b a then (1 : ℝ) else 0)) := by
    simp only [Finset.sum_add_distrib]
  have hAB_pos : (0 : ℝ) < (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
    exact mul_pos hA hB
  nlinarith [hupper, hsum_r, hsum_s, hsplit, hsum, hAB_pos]

end Arxiv180908324R2H1

theorem OMA.solution : OMA.R_arxiv_1809_08324_R2.H1 :=
  Arxiv180908324R2H1.solve_H1
