import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduce Manifold Globalization of Moise 34.1 (`...H1.R1.H1.R1.H1.R1.H2`) into three clean,
modular components following the architecture of `Section34Control.lean`,
`ChartLocalApproximation.lean`, and `Section34Terminal.lean` in
`liao9yuan/differential-geometry-mathdb` (`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`,
Apache-2.0, Copyright (c) 2026 DifferentialGeometry contributors):
* `H1`: Locally finite chart-contained PL 3-ball cover (`PLCellLocallyFiniteCover`) —
  every second-countable T2 PL 3-manifold equipped with a neighborhood assignment `N` admits
  a locally finite cover by chart-contained forward-PA 3-balls subordinate to `N` whose
  interiors cover the manifold;
* `H2`: Chart-local Moise 34.1 (`ChartLocalApproximation`) — Euclidean Moise 34.1 on
  `Δ_3 → ℝ³` lifts to arbitrary continuous injective maps `Δ_3 → M` landing in a single PL
  chart of a metric PL 3-manifold `M`;
* `H3`: Two-atlas controlled manifold globalization — given a single second-countable metric
  3-manifold `M` with two PL atlases `a₁, a₂`, chart-local Moise 34.1 for `(M, a₂)`, and a
  locally finite cover `(ι, γ)` of `M` by chart-contained `a₂`-PL 3-balls whose interiors
  cover `M`, there exists a locally finite stepwise 3D `(a₁, a₂)`-PL cell diagram covering
  `M` with every source/target cell pair contained in some cover ball `γ i '' Δ_3`.

In `main`, we transport the PL atlas `a₁` on `M₁` along `h : M₁ ≃ₜ M₂` to a second PL atlas
`a₁'` on `M₂`, construct Moise Section 34 control neighborhoods `N : M₂ → Set M₂` from `φ`
(`exists_section34ControlNeighborhood`), obtain a subordinate PL 3-ball cover from `H1` and
chart-local Moise 34.1 from `H2`, invoke `H3` on `(M₂, a₁', a₂)`, and pull the source cells
back along `h.symm`.
-/

open Set Topology
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let V3 := Fin 4 → ℝ; let Δ3 := stdSimplex ℝ (Fin 4)
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let pl {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) :=
    ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, let t := e.symm.trans e'; ∀ x ∈ t.source, PA t t.source x
  let FE {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (α : V3 → M) :=
    ContinuousOn α Δ3 ∧ InjOn α Δ3 ∧ ∀ x ∈ Δ3, PA (a.chartAt (α x) ∘ α) Δ3 x
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] (a : ChartedSpace E M),
    pl a → ∀ N : M → Set M, (∀ y, N y ∈ 𝓝 y) →
    ∃ (ι : Type) (γ : ι → V3 → M),
      (∀ i, FE a (γ i) ∧ (∃ e ∈ a.atlas, γ i '' Δ3 ⊆ e.source) ∧ ∃ y, γ i '' Δ3 ⊆ N y) ∧
      LocallyFinite (fun i => γ i '' Δ3) ∧ (⋃ i, interior (γ i '' Δ3)) = univ

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let V3 := Fin 4 → ℝ; let Δ3 := stdSimplex ℝ (Fin 4)
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let pl {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) :=
    ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, let t := e.symm.trans e'; ∀ x ∈ t.source, PA t t.source x
  let FE {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (α : V3 → M) :=
    ContinuousOn α Δ3 ∧ InjOn α Δ3 ∧ ∀ x ∈ Δ3, PA (a.chartAt (α x) ∘ α) Δ3 x
  (∀ h : V3 → E, ContinuousOn h Δ3 → InjOn h Δ3 → ∀ ε : ℝ, 0 < ε →
    ∃ f : V3 → E, ContinuousOn f Δ3 ∧ InjOn f Δ3 ∧
      (∀ x ∈ Δ3, PA f Δ3 x) ∧ ∀ x ∈ Δ3, dist (f x) (h x) < ε) →
  ∀ (M : Type) [MetricSpace M] (a : ChartedSpace E M), pl a →
    ∀ e ∈ a.atlas, ∀ g : V3 → M, ContinuousOn g Δ3 → InjOn g Δ3 → g '' Δ3 ⊆ e.source →
    ∀ ε : ℝ, 0 < ε → ∃ f : V3 → M, FE a f ∧ f '' Δ3 ⊆ e.source ∧ ∀ x ∈ Δ3, dist (f x) (g x) < ε

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let V (d : ℕ) := Fin (d + 1) → ℝ
  let Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1)); let bd (d : ℕ) := {x ∈ Δ d | ∃ i, x i = 0}
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let pl {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) :=
    ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, let t := e.symm.trans e'; ∀ x ∈ t.source, PA t t.source x
  let FE {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (d : ℕ) (α : V d → M) :=
    ContinuousOn α (Δ d) ∧ InjOn α (Δ d) ∧ ∀ x ∈ Δ d, PA (a.chartAt (α x) ∘ α) (Δ d) x
  ∀ (M : Type) [MetricSpace M] [SecondCountableTopology M] (a₁ a₂ : ChartedSpace E M),
    pl a₁ → pl a₂ →
    (∀ e ∈ a₂.atlas, ∀ g : V 3 → M, ContinuousOn g (Δ 3) → InjOn g (Δ 3) →
      g '' Δ 3 ⊆ e.source → ∀ ε : ℝ, 0 < ε →
      ∃ f : V 3 → M, FE a₂ 3 f ∧ f '' Δ 3 ⊆ e.source ∧ ∀ x ∈ Δ 3, dist (f x) (g x) < ε) →
    ∀ (ι : Type) (γ : ι → V 3 → M),
      (∀ i, FE a₂ 3 (γ i) ∧ ∃ e ∈ a₂.atlas, γ i '' Δ 3 ⊆ e.source) →
      LocallyFinite (fun i => γ i '' Δ 3) → (⋃ i, interior (γ i '' Δ 3)) = univ →
      ∃ (Λ : Type) (d : Λ → ℕ) (α β : (l : Λ) → V (d l) → M),
        let S l := α l '' Δ (d l); let T l := β l '' Δ (d l)
        let Sb l := α l '' bd (d l); let Tb l := β l '' bd (d l)
        let F l := {m | d m < d l ∧ S m ⊆ Sb l ∧ T m ⊆ Tb l}
        (∀ l, d l ≤ 3 ∧ FE a₁ (d l) (α l) ∧ FE a₂ (d l) (β l) ∧
          Sb l ⊆ ⋃ m ∈ F l, S m ∧ Tb l ⊆ ⋃ m ∈ F l, T m) ∧
        (∀ k k', k ≠ k' → S k ∩ S k' ⊆ Sb k ∪ Sb k' ∧ T k ∩ T k' ⊆ Tb k ∪ Tb k') ∧
        LocallyFinite S ∧ (⋃ l, S l) = univ ∧ ∀ l, ∃ i, S l ∪ T l ⊆ γ i '' Δ 3

section Helpers

private theorem trans_symm_homeomorph_source {M₁ M₂ E : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace E] (h : M₁ ≃ₜ M₂)
    (e₁ e₂ : OpenPartialHomeomorph M₁ E) :
    ((h.symm.toOpenPartialHomeomorph.trans e₁).symm.trans
      (h.symm.toOpenPartialHomeomorph.trans e₂)).source = (e₁.symm.trans e₂).source := by
  ext z
  simp

private theorem trans_symm_homeomorph_toFun {M₁ M₂ E : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace E] (h : M₁ ≃ₜ M₂)
    (e₁ e₂ : OpenPartialHomeomorph M₁ E) :
    ((h.symm.toOpenPartialHomeomorph.trans e₁).symm.trans
      (h.symm.toOpenPartialHomeomorph.trans e₂) : E → E) = (e₁.symm.trans e₂ : E → E) := by
  funext z
  simp

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hCover hChartM hGlob h341 M₁ M₂ _ _ _ _ _ a₁ a₂ ha₁ ha₂ h φ hφ hφpos
  let E := EuclideanSpace ℝ (Fin 3)
  let a₁' : ChartedSpace E M₂ :=
    { atlas := (fun e => h.symm.toOpenPartialHomeomorph.trans e) '' a₁.atlas
      chartAt := fun y => h.symm.toOpenPartialHomeomorph.trans (a₁.chartAt (h.symm y))
      mem_chart_source := fun y => by
        simp [a₁.mem_chart_source]
      chart_mem_atlas := fun y => ⟨a₁.chartAt (h.symm y), a₁.chart_mem_atlas _, rfl⟩ }
  have ha₁' : ∀ e ∈ a₁'.atlas, ∀ e' ∈ a₁'.atlas,
      let t := e.symm.trans e'
      ∀ x ∈ t.source,
        ∃ (m : ℕ) (C : Fin m → Set E) (F : Fin m → E →ᵃ[ℝ] E),
          (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → E →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
            C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ t.source ∧ EqOn t (F i) (C i)) ∧
          (⋃ i, C i) ∈ 𝓝[t.source] x := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
    dsimp only
    intro x hx
    have hsrc := trans_symm_homeomorph_source h e₁ e₂
    have hfun := trans_symm_homeomorph_toFun h e₁ e₂
    rw [hsrc] at hx ⊢
    rw [hfun]
    exact ha₁ e₁ he₁ e₂ he₂ x hx
  let N : M₂ → Set M₂ := fun y =>
    Metric.ball y (φ (h.symm y) / 4) ∩ (φ ∘ h.symm) ⁻¹' Ioi (φ (h.symm y) / 2)
  have hNnhds : ∀ y : M₂, N y ∈ 𝓝 y := by
    intro y
    have hpos : 0 < φ (h.symm y) := hφpos (h.symm y)
    refine (Metric.isOpen_ball.inter
      (isOpen_Ioi.preimage (hφ.comp h.symm.continuous))).mem_nhds ?_
    refine ⟨Metric.mem_ball_self (by linarith), ?_⟩
    show φ (h.symm y) / 2 < φ (h.symm y)
    linarith
  have hNdist : ∀ y w z : M₂, w ∈ N y → z ∈ N y → ∀ x : M₁, h x ∈ N y → dist w z < φ x := by
    intro y w z hw hz x hx
    have hw' : dist w y < φ (h.symm y) / 4 := Metric.mem_ball.mp hw.1
    have hz' : dist y z < φ (h.symm y) / 4 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hz.1
    have htri := dist_triangle w y z
    have hφx : φ (h.symm y) / 2 < φ x := by
      have hx' : φ (h.symm y) / 2 < φ (h.symm (h x)) := hx.2
      simpa using hx'
    linarith
  obtain ⟨ι, γ, hγ, hγLF, hγcov⟩ := hCover M₂ a₂ ha₂ N hNnhds
  obtain ⟨Λ, d, α', β, hcell, hmeet, hLF', hcov', hsubγ⟩ :=
    hGlob M₂ a₁' a₂ ha₁' ha₂ (hChartM h341 M₂ a₂ ha₂) ι γ
      (fun i => ⟨(hγ i).1, (hγ i).2.1⟩) hγLF hγcov
  let s : Λ → Set Λ := fun l =>
    {m | d m < d l ∧
      α' m '' stdSimplex ℝ (Fin (d m + 1)) ⊆
        α' l '' {x ∈ stdSimplex ℝ (Fin (d l + 1)) | ∃ i, x i = 0} ∧
      β m '' stdSimplex ℝ (Fin (d m + 1)) ⊆
        β l '' {x ∈ stdSimplex ℝ (Fin (d l + 1)) | ∃ i, x i = 0}}
  refine ⟨Λ, d, s, fun l => h.symm ∘ α' l, β, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    obtain ⟨hdl, hα', hβ, hSb', hTb'⟩ := hcell l
    refine ⟨hdl, ⟨h.symm.continuous.comp_continuousOn hα'.1,
      h.symm.injective.injOn.comp hα'.2.1 (mapsTo_univ _ _), fun x hx => hα'.2.2 x hx⟩,
      hβ, ?_, hTb', ?_⟩
    · dsimp only
      calc (h.symm ∘ α' l) '' {x ∈ stdSimplex ℝ (Fin (d l + 1)) | ∃ i, x i = 0}
          = h.symm '' (α' l '' {x ∈ stdSimplex ℝ (Fin (d l + 1)) | ∃ i, x i = 0}) :=
            image_comp h.symm (α' l) _
        _ ⊆ h.symm '' (⋃ m ∈ s l, α' m '' stdSimplex ℝ (Fin (d m + 1))) := image_mono hSb'
        _ = ⋃ m ∈ s l, (h.symm ∘ α' m) '' stdSimplex ℝ (Fin (d m + 1)) := by
            simp only [image_iUnion, image_comp]
    · intro m hm
      dsimp only
      refine ⟨hm.1, ?_, hm.2.2⟩
      rw [image_comp, image_comp]
      exact image_mono hm.2.1
  · intro k k' hne
    dsimp only
    refine ⟨?_, (hmeet k k' hne).2⟩
    rw [image_comp, image_comp, image_comp, image_comp, ← image_inter h.symm.injective,
      ← image_union]
    exact image_mono (hmeet k k' hne).1
  · dsimp only
    have hpre : (fun l => (h.symm ∘ α' l) '' stdSimplex ℝ (Fin (d l + 1))) =
        (fun l => h ⁻¹' (α' l '' stdSimplex ℝ (Fin (d l + 1)))) := by
      funext l
      ext x
      simp only [image_comp, mem_image, mem_preimage, h.symm_apply_eq]
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨h x, hx, rfl⟩⟩
    rw [hpre]
    exact hLF'.preimage_continuous h.continuous
  · dsimp only
    calc (⋃ l, (h.symm ∘ α' l) '' stdSimplex ℝ (Fin (d l + 1)))
        = h.symm '' (⋃ l, α' l '' stdSimplex ℝ (Fin (d l + 1))) := by
          simp only [image_iUnion, image_comp]
      _ = h.symm '' univ := by rw [hcov']
      _ = univ := by rw [image_univ, h.symm.surjective.range_eq]
  · intro l x hx y hy
    dsimp only at hx hy
    obtain ⟨i, hi⟩ := hsubγ l
    obtain ⟨y₀, hy₀⟩ := (hγ i).2.2
    rw [image_comp] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzx : h (h.symm z) ∈ N y₀ := by
      rw [h.apply_symm_apply]
      exact hy₀ (hi (Or.inl hz))
    exact hNdist y₀ y (h (h.symm z)) (hy₀ (hi (Or.inr hy))) hzx (h.symm z) hzx

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
