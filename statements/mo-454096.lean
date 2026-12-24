import Mathlib

/-!
# Counting integral matrices of fixed rank over number fields

Source <https://mathoverflow.net/questions/454096>

This states the number-field generalization sought in the question, using the
ball case of Theorem 2 of Gargava, Serban, Viazovska and Viglino
<https://doi.org/10.1007/s40993-026-00792-5>. The norm is Euclidean in the
archimedean embedding, summing over all embeddings into ℂ, with both members
of each conjugate pair. The fixed scaling of this norm is absorbed in the
constants. Rank is taken after mapping the entries into the field.

The count is finite before it is represented by a natural cardinality. The
normalized error includes a logarithm in the degree-one, rank-one case with
dimensions differing by one, as in the cited theorem.
-/

namespace OMA.S_mo_454096

open NumberField
open scoped BigOperators

noncomputable def archimedeanNorm {K : Type*} [Field K] [NumberField K]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝓞 K)) : ℝ := by
  classical
  letI := Fintype.ofFinite (K →+* ℂ)
  exact Real.sqrt (∑ σ : K →+* ℂ, ∑ i : Fin m, ∑ j : Fin n, ‖σ (A i j : K)‖ ^ 2)

def countedMatrices (K : Type*) [Field K] [NumberField K] (m n k : ℕ) (T : ℝ) :
    Set (Matrix (Fin m) (Fin n) (𝓞 K)) :=
  {A | (A.map (fun entry => (entry : K))).rank = k ∧ archimedeanNorm A ≤ T}

theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] (m n k : ℕ), 0 < k → k ≤ m → m < n →
      (∀ T : ℝ, (countedMatrices K m n k T).Finite) ∧
      ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ T : ℝ, 2 ≤ T →
        let d := Module.finrank ℚ K
        |((countedMatrices K m n k T).ncard : ℝ) / T ^ (k * n * d) - C| ≤
          B / T * (if d = 1 ∧ k = 1 ∧ m + 1 = n then Real.log T else 1) := by sorry

end OMA.S_mo_454096
