import Mathlib

/-!
# The determinant formula in Lemma lem:K_i-prod of Deng's paper on half-harmonic maps

Source: https://arxiv.org/abs/2107.08521, Lemma lem:K_i-prod (Bin Deng, "Non-degeneracy and
quantitative stability of half-harmonic maps from R to S").

For j > 0 the lemma lists every entry J_kl (k ≤ l) of the 5 × 5 matrix
𝒥 = (J_kl), J_kl = ⟨K_k ψ_j, K_l ψ_j⟩, and then states its determinant. With u = j⁴ + 1:
J_11 = 4π, J_12 = J_14 = 2(2 + j⁴)π/u, J_13 = -J_15 = -2j²π/u,
J_22 = J_44 = (1 + (2j⁸ + 5j⁴ + 5)/u²)π, J_23 = -2j²π/u², J_24 = (2j⁴ + 6)π/u²,
J_25 = 2j²(j⁴ + 3)π/u², J_33 = J_55 = (1 + (3j⁴ + 1)/u²)π, J_34 = -2j²(j⁴ + 3)π/u²,
J_35 = (2 - 2j⁴)π/u², J_45 = 2j²π/u², and
  det 𝒥 = j⁸ (3j¹⁶ + 22j¹² + 51j⁸ + 48j⁴ + 16) / u⁶ · π⁵.

Conventions: the J_kl are real inner products, so 𝒥 is symmetric and the listed entries
determine it; Jmat j below is that matrix (0-indexed, Jmat j (k - 1) (l - 1) = J_kl). The
statement is the lemma's determinant formula for this matrix, for every real j > 0.

Credit: @yhay81

Not stated: the definition of the kernel elements K_k ψ_j and the inner product, and the
paper's non-degeneracy and stability results.
-/

namespace OMA.S_arxiv_2107_08521

open Real

/-- The matrix 𝒥 with the entries listed in the lemma (symmetric, 0-indexed). -/
noncomputable def Jmat (j : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let u := j ^ 4 + 1
  let J12 := 2 * (2 + j ^ 4) * π / u
  let J13 := -2 * j ^ 2 * π / u
  let J22 := (1 + (2 * j ^ 8 + 5 * j ^ 4 + 5) / u ^ 2) * π
  let J23 := -2 * j ^ 2 / u ^ 2 * π
  let J24 := (2 * j ^ 4 + 6) / u ^ 2 * π
  let J25 := 2 * j ^ 2 * (j ^ 4 + 3) / u ^ 2 * π
  let J33 := (1 + (3 * j ^ 4 + 1) / u ^ 2) * π
  let J34 := -(2 * j ^ 2 * (j ^ 4 + 3) / u ^ 2 * π)
  let J35 := (2 - 2 * j ^ 4) / u ^ 2 * π
  let J45 := 2 * j ^ 2 * π / u ^ 2
  !![4 * π, J12, J13, J12, -J13;
     J12, J22, J23, J24, J25;
     J13, J23, J33, J34, J35;
     J12, J24, J34, J22, J45;
     -J13, J25, J35, J45, J33]

theorem main : ∀ j : ℝ, 0 < j →
    (Jmat j).det =
      j ^ 8 * (3 * j ^ 16 + 22 * j ^ 12 + 51 * j ^ 8 + 48 * j ^ 4 + 16) / (j ^ 4 + 1) ^ 6 * π ^ 5 := by
  sorry

end OMA.S_arxiv_2107_08521
