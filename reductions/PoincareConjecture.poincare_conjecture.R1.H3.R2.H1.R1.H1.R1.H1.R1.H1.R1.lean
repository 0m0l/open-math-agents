import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduce Moise's 3D open injective PL approximation theorem (`...H1.R1.H1`) at the natural
Section 34 cell-diagram boundary into two classical components:
* `H1`: Moise Section 34 locally finite PL cell-diagram existence — given a homeomorphism
  `h : M₁ ≃ₜ M₂` between second-countable PL 3-manifolds and a positive continuous error bound
  `φ : M₁ → ℝ`, there exists a locally finite 3-dimensional PL cell diagram covering `M₁` with
  matching face/boundary/intersection incidence on `M₁` and `M₂` whose cells satisfy
  `dist y (h x) < φ x`;
* `H2`: Locally finite 3D PL cell-diagram assembly — every locally finite 3-dimensional PL cell
  diagram covering `M₁` assembles (by Alexander radial cone extension on `stdSimplex`, skeleton
  induction `d = 0, 1, 2, 3`, and locally finite closed PL pasting) into a continuous injective
  locally piecewise-affine map `f : M₁ → M₂` carrying each source cell onto the corresponding
  target cell.

Aligned with `Section34CellDiagram` and `LabelledCellAssembly` in
`liao9yuan/differential-geometry-mathdb` (`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, Apache-2.0,
Copyright (c) 2026 DifferentialGeometry contributors).
-/

open Set Topology
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let V (d : ℕ) := Fin (d + 1) → ℝ
  let Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1)); let bd (d : ℕ) := {x ∈ Δ d | ∃ i, x i = 0}
  let HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let pl {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) :=
    ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, ∀ x ∈ (e.symm.trans e').source,
      PA (e.symm.trans e') (e.symm.trans e').source x
  let Emb {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (d : ℕ) (α : V d → M) :=
    let c := a.chartAt
    ContinuousOn α (Δ d) ∧ (∀ x ∈ Δ d, PA (c (α x) ∘ α) (Δ d) x) ∧
    ∃ α' : M → V d, LeftInvOn α' α (Δ d) ∧
      ∀ y ∈ α '' Δ d, PA (α' ∘ (c y).symm) ((c y).symm ⁻¹' (α '' Δ d)) (c y y)
  ∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂] (a₁ : ChartedSpace E M₁) (a₂ : ChartedSpace E M₂),
    pl a₁ → pl a₂ → ∀ (h : M₁ ≃ₜ M₂) (φ : M₁ → ℝ), Continuous φ → (∀ x, 0 < φ x) →
    ∃ (Λ : Type) (dim : Λ → ℕ) (face : Λ → Set Λ) (α : (l : Λ) → V (dim l) → M₁)
      (β : (l : Λ) → V (dim l) → M₂),
      let S l := α l '' Δ (dim l); let T l := β l '' Δ (dim l)
      (∀ l, dim l ≤ 3 ∧ Emb a₁ (dim l) (α l) ∧ Emb a₂ (dim l) (β l) ∧
        α l '' bd (dim l) = ⋃ m ∈ face l \ {l}, S m ∧ β l '' bd (dim l) = ⋃ m ∈ face l \ {l}, T m) ∧
      (∀ l m, (m ∈ face l → m = l ∨ dim m < dim l) ∧
        S l ∩ S m = ⋃ k ∈ face l ∩ face m, S k ∧ T l ∩ T m = ⋃ k ∈ face l ∩ face m, T k) ∧
      (∀ x : M₁, ∃ W ∈ 𝓝 x, {l | (S l ∩ W).Nonempty}.Finite) ∧ (⋃ l, S l) = univ ∧
      ∀ l, ∀ x ∈ S l, ∀ y ∈ T l, dist y (h x) < φ x

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let V (d : ℕ) := Fin (d + 1) → ℝ
  let Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1))
  let bd (d : ℕ) := {x ∈ Δ d | ∃ i, x i = 0}
  let HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let Emb {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (d : ℕ) (α : V d → M) :=
    let c := a.chartAt
    ContinuousOn α (Δ d) ∧ (∀ x ∈ Δ d, PA (c (α x) ∘ α) (Δ d) x) ∧
    ∃ α' : M → V d, LeftInvOn α' α (Δ d) ∧
      ∀ y ∈ α '' Δ d, PA (α' ∘ (c y).symm) ((c y).symm ⁻¹' (α '' Δ d)) (c y y)
  ∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
    (a₁ : ChartedSpace E M₁) (a₂ : ChartedSpace E M₂) (Λ : Type) (dim : Λ → ℕ) (face : Λ → Set Λ)
    (α : (l : Λ) → V (dim l) → M₁) (β : (l : Λ) → V (dim l) → M₂),
    let S l := α l '' Δ (dim l); let T l := β l '' Δ (dim l)
    (∀ l, dim l ≤ 3 ∧ Emb a₁ (dim l) (α l) ∧ Emb a₂ (dim l) (β l) ∧
      α l '' bd (dim l) = ⋃ m ∈ face l \ {l}, S m ∧
      β l '' bd (dim l) = ⋃ m ∈ face l \ {l}, T m) →
    (∀ l m, (m ∈ face l → m = l ∨ dim m < dim l) ∧
      S l ∩ S m = ⋃ k ∈ face l ∩ face m, S k ∧ T l ∩ T m = ⋃ k ∈ face l ∩ face m, T k) →
    (∀ x : M₁, ∃ W ∈ 𝓝 x, {l | (S l ∩ W).Nonempty}.Finite) → (⋃ l, S l) = univ →
    ∃ f : M₁ → M₂, Continuous f ∧ Function.Injective f ∧
      (∀ x, PA (a₂.chartAt (f x) ∘ f ∘ (a₁.chartAt x).symm) univ (a₁.chartAt x x)) ∧
      ∀ l, f '' S l = T l

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro hDiag hAss M₁ M₂ _ _ _ _ _ a₁ a₂ ha₁ ha₂ h φ hφ hφpos
  obtain ⟨Λ, dim, face, α, β, hcell, hpair, hLF, hcov, hprox⟩ :=
    hDiag M₁ M₂ a₁ a₂ ha₁ ha₂ h φ hφ hφpos
  obtain ⟨f, hfcont, hfinj, hfpl, hfim⟩ :=
    hAss M₁ M₂ a₁ a₂ Λ dim face α β hcell hpair hLF hcov
  refine ⟨f, hfcont, hfinj, fun x => ?_, fun x => ?_⟩
  · obtain ⟨m, C, A, hC, hmem⟩ := hfpl x
    refine ⟨m, C, A, fun i => ⟨(hC i).1, (hC i).2.2⟩, ?_⟩
    rwa [nhdsWithin_univ] at hmem
  · obtain ⟨l, hl⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    exact hprox l x hl (f x) (hfim l ▸ mem_image_of_mem f hl)

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1
