import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduce Moise Section 34 locally finite PL cell-diagram existence (`...H1.R1.H1.R1.H1`) along its
natural architectural seam into three classical components:
* `H1`: Moise's Theorem 34.1 (Euclidean 3-ball PL approximation) — every continuous injective map
  from the standard 3-simplex `Δ_3` into `ℝ³` can be arbitrarily closely approximated by a
  continuous injective piecewise-affine map on `Δ_3`;
* `H2`: Manifold globalization of Moise 34.1 — given `Moise 34.1`, every homeomorphism
  `h : M₁ ≃ₜ M₂` between second-countable PL 3-manifolds admits a locally finite forward-PA
  stepwise 3D PL cell diagram covering `M₁` subordinate to any positive continuous `φ : M₁ → ℝ`;
* `H3`: Compact simplex PL inverse theorem — every continuous injective forward piecewise-affine
  map `α : Δ_d → M` into a T2 charted 3-manifold admits a piecewise-affine left inverse on
  `α '' Δ_d`.

In `main`, stepwise incidence recognition (adapted from `CellFaceRecognition.lean` in
`liao9yuan/differential-geometry-mathdb`, `9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, Apache-2.0,
Copyright (c) 2026 DifferentialGeometry contributors) upgrades the stepwise cell diagram from
`H2 H1` to full transitive face/boundary/intersection incidence, and `H3` supplies the
piecewise-affine left inverses `α', β'` on every cell.
-/

open Set Topology
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let Δ3 := stdSimplex ℝ (Fin 4)
  let HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ (h : (Fin 4 → ℝ) → E), ContinuousOn h Δ3 → InjOn h Δ3 → ∀ ε : ℝ, 0 < ε →
    ∃ f : (Fin 4 → ℝ) → E, ContinuousOn f Δ3 ∧ InjOn f Δ3 ∧
      (∀ x ∈ Δ3, PA f Δ3 x) ∧ ∀ x ∈ Δ3, dist (f x) (h x) < ε

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let V (d : ℕ) := Fin (d + 1) → ℝ
  let Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1)); let bd (d : ℕ) := {x ∈ Δ d | ∃ i, x i = 0}
  let HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let pl {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) :=
    ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, let t := e.symm.trans e'; ∀ x ∈ t.source, PA t t.source x
  let FE {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (d : ℕ) (α : V d → M) :=
    ContinuousOn α (Δ d) ∧ InjOn α (Δ d) ∧ ∀ x ∈ Δ d, PA (a.chartAt (α x) ∘ α) (Δ d) x
  (∀ (h : V 3 → E), ContinuousOn h (Δ 3) → InjOn h (Δ 3) → ∀ ε : ℝ, 0 < ε →
    ∃ f : V 3 → E, ContinuousOn f (Δ 3) ∧ InjOn f (Δ 3) ∧
      (∀ x ∈ Δ 3, PA f (Δ 3) x) ∧ ∀ x ∈ Δ 3, dist (f x) (h x) < ε) →
  ∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂] (a₁ : ChartedSpace E M₁) (a₂ : ChartedSpace E M₂),
    pl a₁ → pl a₂ → ∀ (h : M₁ ≃ₜ M₂) (φ : M₁ → ℝ), Continuous φ → (∀ x, 0 < φ x) →
    ∃ (Λ : Type) (d : Λ → ℕ) (s : Λ → Set Λ) (α : (l : Λ) → V (d l) → M₁)
      (β : (l : Λ) → V (d l) → M₂),
      let S l := α l '' Δ (d l); let T l := β l '' Δ (d l)
      let Sb l := α l '' bd (d l); let Tb l := β l '' bd (d l)
      (∀ l, d l ≤ 3 ∧ FE a₁ (d l) (α l) ∧ FE a₂ (d l) (β l) ∧
        Sb l ⊆ ⋃ m ∈ s l, S m ∧ Tb l ⊆ ⋃ m ∈ s l, T m ∧
        ∀ m ∈ s l, d m < d l ∧ S m ⊆ Sb l ∧ T m ⊆ Tb l) ∧
      (∀ k k', k ≠ k' → S k ∩ S k' ⊆ Sb k ∪ Sb k' ∧ T k ∩ T k' ⊆ Tb k ∪ Tb k') ∧
      LocallyFinite S ∧ (⋃ l, S l) = univ ∧ ∀ l, ∀ x ∈ S l, ∀ y ∈ T l, dist y (h x) < φ x

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let V (d : ℕ) := Fin (d + 1) → ℝ
  let Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1))
  let HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] (a : ChartedSpace E M) (d : ℕ) (α : V d → M),
    ContinuousOn α (Δ d) → InjOn α (Δ d) → (∀ x ∈ Δ d, PA (a.chartAt (α x) ∘ α) (Δ d) x) →
    ∃ α' : M → V d, LeftInvOn α' α (Δ d) ∧
      ∀ y ∈ α '' Δ d, PA (α' ∘ (a.chartAt y).symm)
        ((a.chartAt y).symm ⁻¹' (α '' Δ d)) (a.chartAt y y)

section Helpers

private theorem eq_or_dim_lt_of_reflTransGen {Λ : Type} {step : Λ → Λ → Prop} {dim : Λ → ℕ}
    (hdim : ∀ m l, step m l → dim m < dim l) {m l : Λ}
    (h : Relation.ReflTransGen step m l) : m = l ∨ dim m < dim l := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | hlt
    · exact Or.inr (hdim _ _ hbc)
    · exact Or.inr (hlt.trans (hdim _ _ hbc))

private theorem subset_of_reflTransGen_of_step {Λ M : Type} {step : Λ → Λ → Prop} {tc tcBd : Λ → Set M}
    (hstep : ∀ m l, step m l → tc m ⊆ tcBd l) (hsub : ∀ l, tcBd l ⊆ tc l) {m l : Λ}
    (h : Relation.ReflTransGen step m l) : tc m ⊆ tc l := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ hbc ih => exact ih.trans ((hstep _ _ hbc).trans (hsub _))

private theorem exists_reflTransGen_mem_sdiff_boundary {Λ M : Type} {step : Λ → Λ → Prop}
    {dim : Λ → ℕ} {tc tcBd : Λ → Set M} (hdim : ∀ m l, step m l → dim m < dim l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m) (l : Λ) {y : M} (hy : y ∈ tc l) :
    ∃ k, Relation.ReflTransGen step k l ∧ y ∈ tc k ∧ y ∉ tcBd k := by
  suffices key : ∀ n, ∀ l, dim l = n → y ∈ tc l →
      ∃ k, Relation.ReflTransGen step k l ∧ y ∈ tc k ∧ y ∉ tcBd k from key _ l rfl hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hyl
    by_cases hyb : y ∈ tcBd l
    · obtain ⟨m, hml, hym⟩ := mem_iUnion₂.mp (hbd l hyb)
      obtain ⟨k, hk, hyk, hyk'⟩ := ih (dim m) (hl ▸ hdim m l hml) m rfl hym
      exact ⟨k, hk.tail hml, hyk, hyk'⟩
    · exact ⟨l, Relation.ReflTransGen.refl, hyl, hyb⟩

private theorem boundary_eq_and_inter_eq_of_step {Λ M : Type} {step : Λ → Λ → Prop} {dim : Λ → ℕ}
    {tc tcBd : Λ → Set M} (hdim : ∀ m l, step m l → dim m < dim l)
    (hstep : ∀ m l, step m l → tc m ⊆ tcBd l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m) (hsub : ∀ l, tcBd l ⊆ tc l)
    (hmeet : ∀ k k', k ≠ k' → tc k ∩ tc k' ⊆ tcBd k ∪ tcBd k') :
    let F : Λ → Set Λ := fun l => {m | Relation.ReflTransGen step m l}
    (∀ l, tcBd l = ⋃ m ∈ F l \ {l}, tc m) ∧ ∀ l m, tc l ∩ tc m = ⋃ k ∈ F l ∩ F m, tc k := by
  intro F
  refine ⟨fun l => Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun m hm => ?_),
    fun l m => Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun k hk => ?_)⟩
  · obtain ⟨m, hml, hym⟩ := mem_iUnion₂.mp (hbd l hy)
    refine mem_iUnion₂.mpr ⟨m, ⟨Relation.ReflTransGen.single hml, fun h => ?_⟩, hym⟩
    rw [mem_singleton_iff] at h
    subst h
    exact lt_irrefl _ (hdim _ _ hml)
  · obtain ⟨hml, hne⟩ := hm
    rcases Relation.ReflTransGen.cases_tail hml with h | ⟨c, hmc, hcl⟩
    · exact absurd (mem_singleton_iff.mpr h.symm) hne
    · exact (subset_of_reflTransGen_of_step hstep hsub hmc).trans (hstep c l hcl)
  · obtain ⟨k, hkl, hyk, hyk'⟩ := exists_reflTransGen_mem_sdiff_boundary hdim hbd l hy.1
    obtain ⟨k', hkm, hyk'', hyk'''⟩ := exists_reflTransGen_mem_sdiff_boundary hdim hbd m hy.2
    by_cases hkk : k = k'
    · subst hkk
      exact mem_iUnion₂.mpr ⟨k, ⟨hkl, hkm⟩, hyk⟩
    · rcases hmeet k k' hkk ⟨hyk, hyk''⟩ with h | h
      · exact absurd h hyk'
      · exact absurd h hyk'''
  · exact subset_inter (subset_of_reflTransGen_of_step hstep hsub hk.1)
      (subset_of_reflTransGen_of_step hstep hsub hk.2)

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h341 hGlob hInv M₁ M₂ _ _ _ _ _ a₁ a₂ ha₁ ha₂ h φ hφ hφpos
  obtain ⟨Λ, d, s, α, β, hcell, hmeet, hLF, hcov, hprox⟩ :=
    hGlob h341 M₁ M₂ a₁ a₂ ha₁ ha₂ h φ hφ hφpos
  let step : Λ → Λ → Prop := fun m l => m ∈ s l
  have hS := boundary_eq_and_inter_eq_of_step (step := step)
    (tc := fun l => α l '' stdSimplex ℝ (Fin (d l + 1)))
    (tcBd := fun l => α l '' {x ∈ stdSimplex ℝ (Fin (d l + 1)) | ∃ i, x i = 0})
    (fun m l hml => ((hcell l).2.2.2.2.2 m hml).1)
    (fun m l hml => ((hcell l).2.2.2.2.2 m hml).2.1)
    (fun l => (hcell l).2.2.2.1) (fun l => image_mono fun _ hx => hx.1)
    (fun k k' hne => (hmeet k k' hne).1)
  have hT := boundary_eq_and_inter_eq_of_step (step := step)
    (tc := fun l => β l '' stdSimplex ℝ (Fin (d l + 1)))
    (tcBd := fun l => β l '' {x ∈ stdSimplex ℝ (Fin (d l + 1)) | ∃ i, x i = 0})
    (fun m l hml => ((hcell l).2.2.2.2.2 m hml).1)
    (fun m l hml => ((hcell l).2.2.2.2.2 m hml).2.2)
    (fun l => (hcell l).2.2.2.2.1) (fun l => image_mono fun _ hx => hx.1)
    (fun k k' hne => (hmeet k k' hne).2)
  refine ⟨Λ, d, fun l => {m | Relation.ReflTransGen step m l}, α, β,
    fun l => ⟨(hcell l).1,
      ⟨(hcell l).2.1.1, (hcell l).2.1.2.2,
        hInv M₁ a₁ (d l) (α l) (hcell l).2.1.1 (hcell l).2.1.2.1 (hcell l).2.1.2.2⟩,
      ⟨(hcell l).2.2.1.1, (hcell l).2.2.1.2.2,
        hInv M₂ a₂ (d l) (β l) (hcell l).2.2.1.1 (hcell l).2.2.1.2.1 (hcell l).2.2.1.2.2⟩,
      hS.1 l, hT.1 l⟩,
    fun l m => ⟨fun hml => eq_or_dim_lt_of_reflTransGen
        (fun a b hab => ((hcell b).2.2.2.2.2 a hab).1) hml,
      hS.2 l m, hT.2 l m⟩,
    fun x => hLF x, hcov, hprox⟩

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
