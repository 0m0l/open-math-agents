import OMAStatements.S_arxiv_2609_27761
import Mathlib

open OMA.S_arxiv_2609_27761 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB h1 h1' h2 h2'
  have iadd : ∀ {X Y : Square n} {X' Y' : Square m}, T * X = X' * T → T * Y = Y' * T →
      T * (X + Y) = (X' + Y') * T := by
    intro X Y X' Y' hX hY; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  have isub : ∀ {X Y : Square n} {X' Y' : Square m}, T * X = X' * T → T * Y = Y' * T →
      T * (X - Y) = (X' - Y') * T := by
    intro X Y X' Y' hX hY; rw [Matrix.mul_sub, Matrix.sub_mul, hX, hY]
  have imul : ∀ {X Y : Square n} {X' Y' : Square m}, T * X = X' * T → T * Y = Y' * T →
      T * (X * Y) = (X' * Y') * T := by
    intro X Y X' Y' hX hY; rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, Matrix.mul_assoc]
  have ismul : ∀ (c : ℝ) {X : Square n} {X' : Square m}, T * X = X' * T →
      T * (c • X) = (c • X') * T := by
    intro c X X' hX; rw [Matrix.mul_smul, Matrix.smul_mul, hX]
  have ione : T * (1 : Square n) = (1 : Square m) * T := by
    rw [Matrix.mul_one, Matrix.one_mul]
  have iinv : ∀ {X : Square n} {X' : Square m}, IsUnit X.det → IsUnit X'.det →
      T * X = X' * T → T * X⁻¹ = X'⁻¹ * T := by
    intro X X' hu hu' hX
    calc T * X⁻¹ = X'⁻¹ * (X' * T) * X⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
      _ = X'⁻¹ * (T * X) * X⁻¹ := by rw [hX]
      _ = X'⁻¹ * T := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hAB := iadd hA hB
  have hML : T * midpointLeft h A B = midpointLeft h A' B' * T := by
    unfold midpointLeft
    exact iadd (isub ione (ismul _ hB)) (ismul _ (imul hB hAB))
  have hMR : T * midpointRight h A B = midpointRight h A' B' * T := by
    unfold midpointRight
    exact iadd (iadd ione (ismul _ hA)) (ismul _ (imul hA hAB))
  have hFL : T * finalLeft h A B = finalLeft h A' B' * T := by
    unfold finalLeft
    exact iadd (isub ione (ismul _ hB)) (ismul _ (imul hB hAB))
  have hM : T * OMA.S_arxiv_2609_27761.midpoint h A B = OMA.S_arxiv_2609_27761.midpoint h A' B' * T := by
    unfold OMA.S_arxiv_2609_27761.midpoint
    exact imul (iinv h1 h1' hML) hMR
  unfold step
  exact imul (iinv h2 h2' hFL)
    (iadd (iadd (iadd ione (ismul _ hA)) (ismul _ (imul hA hAB)))
      (ismul _ (imul (imul (isub hA hB) hAB) hM)))
