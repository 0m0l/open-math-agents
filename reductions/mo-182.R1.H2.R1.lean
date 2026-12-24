import OMAReductions.R_mo_182_R1

namespace OMA.R_mo_182_R1_H2_R1

open OMA.S_mo_182 (relativeCommutant IsJonesTower)
open scoped BigOperators

/-- Minimal 9-vertex graph candidate (`n = 0`). -/
def H1 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (M : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (Ω : H) (idx : ℝ),
    IsJonesTower M e Ω idx ∧
    Module.rank ℂ (relativeCommutant (M 0) (M 2)) = 2 ∧
    5 ≤ Module.rank ℂ (relativeCommutant (M 0) (M 3)) ∧
    (¬ ((relativeCommutant (M 0) (M 3)).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {z | ∃ x y : relativeCommutant (M 0) (M 2),
        z = (x : H →L[ℂ] H) * e 1 * (y : H →L[ℂ] H)}) →
    ∃ (W : Fin 9 → Fin 9 → ℕ) (δ : ℝ) (w : Fin 9 → ℝ)
      (p : ℕ → Fin 9 → ℕ),
      2 < δ ∧ idx = δ ^ 2 ∧
      (∀ i, 0 < w i ∧ (∑ j, (W i j : ℝ) * w j) = δ * w i) ∧
      (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧
      (∀ i j, i.val < 8 → W i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) ∧
      (∀ i, p 0 i = if i.val = 0 then 1 else 0) ∧
      (∀ k j, p (k+1) j = ∑ i, p k i * W i j) ∧
      (∀ k, Module.rank ℂ (relativeCommutant (M 0) (M k)) =
        ((∑ i, p k i ^ 2 : ℕ) : Cardinal)) ∧
      (∀ k, Module.rank ℂ (Subalgebra.center ℂ (relativeCommutant (M 0) (M k))) =
        ((∑ i, if p k i = 0 then (0 : ℕ) else 1) : Cardinal)))

/-- Larger graph candidates with at least `10` vertices (`1 ≤ n`). -/
def H2 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (M : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (Ω : H) (idx : ℝ),
    IsJonesTower M e Ω idx ∧
    Module.rank ℂ (relativeCommutant (M 0) (M 2)) = 2 ∧
    5 ≤ Module.rank ℂ (relativeCommutant (M 0) (M 3)) ∧
    (¬ ((relativeCommutant (M 0) (M 3)).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {z | ∃ x y : relativeCommutant (M 0) (M 2),
        z = (x : H →L[ℂ] H) * e 1 * (y : H →L[ℂ] H)}) →
    ∃ (n : ℕ), 1 ≤ n ∧ ∃ (W : Fin (n+9) → Fin (n+9) → ℕ) (δ : ℝ) (w : Fin (n+9) → ℝ)
      (p : ℕ → Fin (n+9) → ℕ),
      2 < δ ∧ idx = δ ^ 2 ∧
      (∀ i, 0 < w i ∧ (∑ j, (W i j : ℝ) * w j) = δ * w i) ∧
      (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧
      (∀ i j, i.val < 8 → W i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) ∧
      (∀ i, p 0 i = if i.val = 0 then 1 else 0) ∧
      (∀ k j, p (k+1) j = ∑ i, p k i * W i j) ∧
      (∀ k, Module.rank ℂ (relativeCommutant (M 0) (M k)) =
        ((∑ i, p k i ^ 2 : ℕ) : Cardinal)) ∧
      (∀ k, Module.rank ℂ (Subalgebra.center ℂ (relativeCommutant (M 0) (M k))) =
        ((∑ i, if p k i = 0 then (0 : ℕ) else 1) : Cardinal)))

theorem main : H1 → H2 → OMA.R_mo_182_R1.H2 := by
  intro _ h2
  rcases h2 with ⟨H, h1, h2i, h3, M, e, Ω, idx, hT, hr2, hr3, realize⟩
  refine ⟨H, h1, h2i, h3, M, e, Ω, idx, hT, hr2, hr3, ?_⟩
  intro hnot
  rcases realize hnot with ⟨n, _, rest⟩
  exact ⟨n, rest⟩

end OMA.R_mo_182_R1_H2_R1
