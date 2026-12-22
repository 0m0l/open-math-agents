import OMAStatements.S_arxiv_2412_01811
import Mathlib.Data.Nat.Pairing
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Bases

-- Reduction arxiv-2412.01811.R2 of A hyperbolicity conjecture for adjoint bundles
-- Credit: @Shoomie
-- Splits the universe-polymorphic conjecture into three decoupled Type-0 pillars:
--   H1: Cartan-Serre finiteness and nonvanishing of H^0(X, K_X + (3n+1)L)
--   H2: Bertini transverse hyperplane section theorem for nonconstant holomorphic curves in X
--   H3: Fixed-(r, e) non-dominance (single nonzero homogeneous polynomial per curve type)

namespace OMA.R_arxiv_2412_01811_R2

open Set OMA.S_arxiv_2412_01811
open scoped Manifold ContDiff

/-- Existence of a positive-dimensional section basis of K_X + (3n+1)L in Type 0. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
  ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∃ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k ∧
      IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a

/-- Bertini transverse hyperplane section theorem for nonconstant holomorphic curves in X:
every nonconstant holomorphic map from a compact Riemann surface to a projectively embedded
manifold admits a hyperplane section of the very ample system with finite simple zero set. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
  ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∀ (C : Type) [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
      [ConnectedSpace C] [CompactSpace C] [ChartedSpace (Coordinates 1) C]
      [IsManifold (ComplexModel 1) ω C],
    ∀ f : C → X, MDifferentiable (ComplexModel 1) (ComplexModel n) f →
      (∃ x y : C, f x ≠ f y) →
      ∃ coeff : Fin d → ℂ,
        let h := combine s coeff
        let Z := {x : C | atPoint h (f x) = 0}
        Z.Finite ∧
        ∀ x ∈ Z,
          mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) (fun y =>
            h (f x) (chartAt (Coordinates n) (f x) (f y))) x ≠ 0

/-- Fixed-genus, fixed-degree non-dominance in |K_X + (3n+1)L|:
there exists ε > 0 such that for each pair (r, e) with 2r - 2 < ε e, a single nonzero
homogeneous polynomial excludes all sections whose divisor admits a nonconstant curve of
genus r with a transverse hyperplane section having e simple zeros. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace (Coordinates n) X]
    [IsManifold (ComplexModel n) ω X] (U : X → Set X) (L : Transition n X),
    IsTrivializingCover (n := n) U → IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X), 0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∀ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k →
      IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a →
      ∃ ε : ℝ, 0 < ε ∧ ∀ r e : ℕ, 2 * (r : ℝ) - 2 < ε * (e : ℝ) →
        ∃ P : MvPolynomial (Fin k) ℂ, P ≠ 0 ∧ (∃ deg, P.IsHomogeneous deg) ∧
          ∀ c : Fin k → ℂ, c ≠ 0 → MvPolynomial.eval c P ≠ 0 →
            ∀ (C : Type) [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
              [ConnectedSpace C] [CompactSpace C] [ChartedSpace (Coordinates 1) C]
              [IsManifold (ComplexModel 1) ω C] (forms : Fin r → LocalSection 1 C),
              IsGenusBasis forms →
              ∀ f : C → X, MDifferentiable (ComplexModel 1) (ComplexModel n) f →
                (∃ x y : C, f x ≠ f y) → (∀ x : C, atPoint (combine a c) (f x) = 0) →
                ∀ coeff : Fin d → ℂ,
                  let Z := {x : C | atPoint (combine s coeff) (f x) = 0}
                  Z.Finite →
                  (∀ x ∈ Z, mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ)
                    (fun y => combine s coeff (f x) (chartAt (Coordinates n) (f x) (f y))) x ≠ 0) →
                  Nat.card Z ≠ e

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4229168c514fc832c7432f9f0bdddc9404be53c7/reductions/arxiv-2412.01811.R1.lean#L115-L121 (via LTS Wiki)
private lemma pos_dim_of_veryAmple {n m d : ℕ} {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [ChartedSpace (Coordinates n) X] {U : X → Set X}
    {L : Transition n X} {s : Fin d → LocalSection n X}
    (hva : IsVeryAmpleSystem U L m s) : 0 < d := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨j, _, _⟩ := hva.2.1 x₀
  exact Nat.pos_of_ne_zero (fun hd => by subst hd; exact Fin.elim0 j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4229168c514fc832c7432f9f0bdddc9404be53c7/reductions/arxiv-2412.01811.R1.lean#L345-L363 (via LTS Wiki)
private lemma small_of_secondCountable_t2 {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] : Small.{0} X := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable B := hBcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  let φ : X → Set ℕ := fun x => {k : ℕ | ∃ U : B, e U = k ∧ x ∈ (U : Set X)}
  have hφ : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hU, _, hxU, hyV, hdisj⟩ := t2_separation hne
    obtain ⟨W, hWB, hxW, hWU⟩ := hBbasis.exists_subset_of_mem_open hxU hU
    have hyW : y ∉ W := fun hy => Set.disjoint_left.mp hdisj (hWU hy) hyV
    have hmemx : e ⟨W, hWB⟩ ∈ φ x := ⟨⟨W, hWB⟩, rfl, hxW⟩
    rw [hxy] at hmemx
    rcases hmemx with ⟨W', hW'eq, hyW'⟩
    have hW' : W' = ⟨W, hWB⟩ := he hW'eq
    rw [hW'] at hyW'
    exact hyW hyW'
  exact small_of_injective hφ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4229168c514fc832c7432f9f0bdddc9404be53c7/reductions/arxiv-2412.01811.R1.lean#L365-L393 (via LTS Wiki)
private lemma homeo_induced_complex_manifold {m : ℕ} {X X₀ : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [IsManifold (ComplexModel m) ω X] (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace (Coordinates m) X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X (Coordinates m) =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates m) X
        chartAt := fun y =>
          e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates m) (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y =>
          ⟨chartAt (Coordinates m) (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    IsManifold (ComplexModel m) ω X₀ := by
  intro _ e _
  have : HasGroupoid X₀ (contDiffGroupoid ω (ComplexModel m)) := ⟨by
    rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
    have htr : (e.symm.toOpenPartialHomeomorph.trans φ₁).symm.trans
        (e.symm.toOpenPartialHomeomorph.trans φ₂) = φ₁.symm.trans φ₂ := by
      ext z
      · simp
      · simp
      · simp
    rw [htr]
    exact HasGroupoid.compatible (G := contDiffGroupoid ω (ComplexModel m)) hφ₁ hφ₂⟩
  exact ⟨⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4229168c514fc832c7432f9f0bdddc9404be53c7/reductions/arxiv-2412.01811.R1.lean#L395-L450 (via LTS Wiki)
private lemma mdifferentiable_of_induced_chart {m : ℕ} {X X₀ : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace (Coordinates m) X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X (Coordinates m) =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates m) X
        chartAt := fun y =>
          e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates m) (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y =>
          ⟨chartAt (Coordinates m) (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    MDifferentiable (ComplexModel m) (ComplexModel m) e ∧
      MDifferentiable (ComplexModel m) (ComplexModel m) e.symm := by
  intro _ e _
  have he : MDifferentiable (ComplexModel m) (ComplexModel m) e := by
    intro x
    rw [mdifferentiableAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (ComplexModel m) x) x ∈ (extChartAt (ComplexModel m) x).target :=
      (extChartAt (ComplexModel m) x).map_source (mem_extChartAt_source x)
    have hopen : IsOpen (extChartAt (ComplexModel m) x).target := isOpen_extChartAt_target x
    have hchart : ∀ u : X,
        (extChartAt (ComplexModel m) (e x)) (e u) = (extChartAt (ComplexModel m) x) u :=
      fun u => by
        change (chartAt (Coordinates m) (e.symm (e x))) (e.symm (e u)) =
          (chartAt (Coordinates m) x) u
        simp
    refine (differentiableWithinAt_id (s := range (ComplexModel m))
      (x := extChartAt (ComplexModel m) x x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (ComplexModel m) x).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (ComplexModel m) x).right_inv hmem
  have hes : MDifferentiable (ComplexModel m) (ComplexModel m) e.symm := by
    intro y
    rw [mdifferentiableAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (ComplexModel m) y) y ∈ (extChartAt (ComplexModel m) y).target :=
      (extChartAt (ComplexModel m) y).map_source (mem_extChartAt_source y)
    have hopen : IsOpen (extChartAt (ComplexModel m) y).target := isOpen_extChartAt_target y
    refine (differentiableWithinAt_id (s := range (ComplexModel m))
      (x := extChartAt (ComplexModel m) y y)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      exact (extChartAt (ComplexModel m) y).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      exact (extChartAt (ComplexModel m) y).right_inv hmem
  exact ⟨he, hes⟩

private lemma mfderiv_ne_zero_of_comp_homeo {C C₀ : Type*} [TopologicalSpace C]
    [ChartedSpace (Coordinates 1) C] [TopologicalSpace C₀] [ChartedSpace (Coordinates 1) C₀]
    (eC : C ≃ₜ C₀)
    (heC : MDifferentiable (ComplexModel 1) (ComplexModel 1) eC)
    (heCs : MDifferentiable (ComplexModel 1) (ComplexModel 1) eC.symm)
    {g : C → ℂ} {g₀ : C₀ → ℂ} (hcomp : g₀ = g ∘ eC.symm) (x : C)
    (hg₀ : mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) g₀ (eC x) ≠ 0) :
    mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) g x ≠ 0 := by
  obtain ⟨y₀, rfl⟩ : ∃ y₀, eC.symm y₀ = x := ⟨eC x, eC.symm_apply_apply x⟩
  rw [eC.apply_symm_apply] at hg₀
  intro hzero
  apply hg₀
  have hmd₀ : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) g₀ y₀ := by
    by_contra hnot
    exact hg₀ (mfderiv_zero_of_not_mdifferentiableAt hnot)
  have hcomp' : g = g₀ ∘ eC := by
    funext y
    rw [Function.comp_apply, hcomp, Function.comp_apply, eC.symm_apply_apply]
  have hmd : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) g (eC.symm y₀) := by
    rw [hcomp']
    exact (by simpa [eC.apply_symm_apply] using hmd₀ : MDifferentiableAt _ _ g₀ (eC (eC.symm y₀))).comp
      (eC.symm y₀) (heC (eC.symm y₀))
  have hchain := mfderiv_comp (I := ComplexModel 1) (I' := ComplexModel 1) (I'' := 𝓘(ℂ, ℂ))
    y₀ hmd (heCs y₀)
  rw [hcomp, hchain, hzero, ContinuousLinearMap.zero_comp]

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2412_01811.main := by
  intro h1 h2 h3 n hn X _ _ _ _ _ _ _ U L hU hL m d s hm hva
  have hd : 0 < d := pos_dim_of_veryAmple hva
  have hsmallX : Small.{0} X := small_of_secondCountable_t2
  let X₀ : Type := Shrink.{0} X
  let eqX : X ≃ X₀ := equivShrink X
  let instTopX₀ : TopologicalSpace X₀ := TopologicalSpace.induced eqX.symm inferInstance
  let eX : X ≃ₜ X₀ :=
    { toEquiv := eqX
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have instT2X₀ : T2Space X₀ :=
    T2Space.of_injective_continuous eX.symm.injective eX.symm.continuous
  have instSCX₀ : SecondCountableTopology X₀ := eX.symm.isInducing.secondCountableTopology
  have instConnX₀ : ConnectedSpace X₀ := eX.surjective.connectedSpace eX.continuous
  have instCmpX₀ : CompactSpace X₀ :=
    isCompact_univ_iff.mp (by
      have h : (Set.univ : Set X₀) = eX '' Set.univ := by simp [eX.surjective.range_eq]
      rw [h]
      exact isCompact_univ.image eX.continuous)
  let instChX₀ : ChartedSpace (Coordinates n) X₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph X (Coordinates n) =>
        eX.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates n) X
      chartAt := fun y =>
        eX.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (eX.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y =>
        ⟨chartAt (Coordinates n) (eX.symm y), chart_mem_atlas _ _, rfl⟩ }
  have instManX₀ : IsManifold (ComplexModel n) ω X₀ := homeo_induced_complex_manifold eqX
  have ⟨heX_md, _⟩ := mdifferentiable_of_induced_chart (m := n) eqX
  let U₀ : X₀ → Set X₀ := fun a => eX '' U (eX.symm a)
  let L₀ : Transition n X₀ := fun a b z => L (eX.symm a) (eX.symm b) z
  let s₀ : Fin d → LocalSection n X₀ := fun i a z => s i (eX.symm a) z
  have hchartX_app : ∀ a x : X₀,
      chartAt (Coordinates n) a x = chartAt (Coordinates n) (eX.symm a) (eX.symm x) :=
    fun _ _ => rfl
  have hchartX_img : ∀ (a : X₀) (S : Set X),
      chartAt (Coordinates n) a '' (eX '' S) = chartAt (Coordinates n) (eX.symm a) '' S := by
    intro a S
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [hchartX_app]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨eX x, ⟨x, hx, rfl⟩, by simp [hchartX_app]⟩
  have hcanX : ∀ a b : X₀, ∀ z : Coordinates n,
      canonicalTransition a b z = canonicalTransition (eX.symm a) (eX.symm b) z := by
    intro a b z
    unfold canonicalTransition
    have hfun : (fun w => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm w)) =
        fun w => chartAt (Coordinates n) (eX.symm b)
          ((chartAt (Coordinates n) (eX.symm a)).symm w) := by
      funext w
      change chartAt (Coordinates n) (eX.symm b)
        (eX.symm (eX ((chartAt (Coordinates n) (eX.symm a)).symm w))) = _
      simp
    rw [hfun]
  have hU₀ : IsTrivializingCover (n := n) U₀ := by
    intro a
    rcases hU (eX.symm a) with ⟨hopen, hmem, hsub⟩
    refine ⟨eX.isOpenMap _ hopen, ⟨eX.symm a, hmem, eX.apply_symm_apply a⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨trivial, by simpa using hsub hx⟩
  have hL₀ : IsLineBundleTransition U₀ L₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      have hcap : U₀ a ∩ U₀ b = eX '' (U (eX.symm a) ∩ U (eX.symm b)) :=
        (Set.image_inter eX.injective).symm
      rw [hcap, hchartX_img]
      exact hL.1 (eX.symm a) (eX.symm b)
    · intro a x hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [L₀, hchartX_app] using hL.2.1 (eX.symm a) y hy
    · intro a b x hx
      rcases hx with ⟨⟨y, hy, rfl⟩, ⟨y', hy', heq⟩⟩
      have hyy' : y' = y := eX.injective heq
      rw [hyy'] at hy'
      simpa [L₀, hchartX_app] using hL.2.2.1 (eX.symm a) (eX.symm b) y ⟨hy, hy'⟩
    · intro a b c x hx
      rcases hx with ⟨⟨⟨y, hy, rfl⟩, ⟨y₁, hy₁, heq₁⟩⟩, ⟨y₂, hy₂, heq₂⟩⟩
      have h1' : y₁ = y := eX.injective heq₁
      have h2' : y₂ = y := eX.injective heq₂
      rw [h1'] at hy₁
      rw [h2'] at hy₂
      simpa [L₀, hchartX_app] using
        hL.2.2.2 (eX.symm a) (eX.symm b) (eX.symm c) y ⟨⟨hy, hy₁⟩, hy₂⟩
  have hva₀ : IsVeryAmpleSystem U₀ L₀ m s₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · intro a
        rw [hchartX_img]
        exact (hva.1 i).1 (eX.symm a)
      · intro a b x hx
        rcases hx with ⟨⟨y, hy, rfl⟩, ⟨y', hy', heq⟩⟩
        have hyy' : y' = y := eX.injective heq
        rw [hyy'] at hy'
        simpa [s₀, L₀, hchartX_app] using (hva.1 i).2 (eX.symm a) (eX.symm b) y ⟨hy, hy'⟩
    · intro x
      obtain ⟨j, hne, hinj⟩ := hva.2.1 (eX.symm x)
      refine ⟨j, ?_, ?_⟩
      · simpa [atPoint, s₀, hchartX_app] using hne
      · simpa [s₀, hchartX_app] using hinj
    · intro x y hxy
      have hxy' : eX.symm x ≠ eX.symm y := fun h => hxy (eX.symm.injective h)
      obtain ⟨i, j, hne⟩ := hva.2.2 (eX.symm x) (eX.symm y) hxy'
      exact ⟨i, j, by simpa [atPoint, s₀, hchartX_app] using hne⟩
  obtain ⟨k, a₀, hk, ha₀⟩ := h1 n hn X₀ U₀ L₀ hU₀ hL₀ m d s₀ hm hd hva₀
  let a : Fin k → LocalSection n X := fun i b z => a₀ i (eX b) z
  have ha : IsSectionBasis U
      (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a := by
    refine ⟨?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · intro b
        have himg : chartAt (Coordinates n) b '' U b =
            chartAt (Coordinates n) (eX b) '' U₀ (eX b) := by
          simpa [U₀] using (hchartX_img (eX b) (U b)).symm
        rw [himg]
        exact (ha₀.1 i).1 (eX b)
      · intro b c x hx
        have hx₀ : eX x ∈ U₀ (eX b) ∩ U₀ (eX c) :=
          ⟨⟨x, by simpa using hx.1, rfl⟩, ⟨x, by simpa using hx.2, rfl⟩⟩
        have hsec := (ha₀.1 i).2 (eX b) (eX c) (eX x) hx₀
        simpa [a, L₀, hchartX_app, hcanX] using hsec
    · intro h hh
      let h₀ : LocalSection n X₀ := fun b z => h (eX.symm b) z
      have hh₀ : IsSection U₀
          (fun b c z => canonicalTransition b c z * L₀ b c z ^ (3 * n + 1)) h₀ := by
        refine ⟨?_, ?_⟩
        · intro b
          rw [hchartX_img]
          exact hh.1 (eX.symm b)
        · intro b c x hx
          rcases hx with ⟨⟨y, hy, rfl⟩, ⟨y', hy', heq⟩⟩
          have hyy' : y' = y := eX.injective heq
          rw [hyy'] at hy'
          simpa [h₀, L₀, hchartX_app, hcanX] using hh.2 (eX.symm b) (eX.symm c) y ⟨hy, hy'⟩
      obtain ⟨coeff, hcoeff, huniq⟩ := ha₀.2 h₀ hh₀
      refine ⟨coeff, ?_, ?_⟩
      · intro c z hz
        have hz₀ : z ∈ chartAt (Coordinates n) (eX c) '' U₀ (eX c) := by
          simpa [U₀, hchartX_img] using hz
        have heq := hcoeff (eX c) z hz₀
        simpa [h₀, a, combine] using heq
      · intro coeff' hcoeff'
        apply huniq
        intro c₀ z hz₀
        have hz : z ∈ chartAt (Coordinates n) (eX.symm c₀) '' U (eX.symm c₀) := by
          simpa [U₀, hchartX_img] using hz₀
        have heq := hcoeff' (eX.symm c₀) z hz
        simpa [h₀, a, combine] using heq
  obtain ⟨ε, hε, hpoly⟩ := h3 n hn X₀ U₀ L₀ hU₀ hL₀ m d s₀ hm hd hva₀ k a₀ hk ha₀
  refine ⟨k, a, hk, ha, ?_⟩
  let bad : ℕ → MvPolynomial (Fin k) ℂ := fun j =>
    if hlt : 2 * ((Nat.unpair j).1 : ℝ) - 2 < ε * ((Nat.unpair j).2 : ℝ) then
      Classical.choose (hpoly (Nat.unpair j).1 (Nat.unpair j).2 hlt)
    else
      1
  refine ⟨bad, ?_, ?_⟩
  · intro j
    dsimp only [bad]
    split_ifs with hlt
    · have hspec := Classical.choose_spec (hpoly (Nat.unpair j).1 (Nat.unpair j).2 hlt)
      exact ⟨hspec.1, hspec.2.1⟩
    · exact ⟨one_ne_zero, 0, MvPolynomial.isHomogeneous_one (Fin k) ℂ⟩
  · intro c hc hbad
    refine ⟨ε, hε, ?_⟩
    intro C _ _ _ _ _ _ _ r forms hforms f hf_md hf_nc hf_van
    have hsmallC : Small.{0} C := small_of_secondCountable_t2
    let C₀ : Type := Shrink.{0} C
    let eqC : C ≃ C₀ := equivShrink C
    let instTopC₀ : TopologicalSpace C₀ := TopologicalSpace.induced eqC.symm inferInstance
    let eC : C ≃ₜ C₀ :=
      { toEquiv := eqC
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    have instT2C₀ : T2Space C₀ :=
      T2Space.of_injective_continuous eC.symm.injective eC.symm.continuous
    have instSCC₀ : SecondCountableTopology C₀ := eC.symm.isInducing.secondCountableTopology
    have instConnC₀ : ConnectedSpace C₀ := eC.surjective.connectedSpace eC.continuous
    have instCmpC₀ : CompactSpace C₀ :=
      isCompact_univ_iff.mp (by
        have h : (Set.univ : Set C₀) = eC '' Set.univ := by simp [eC.surjective.range_eq]
        rw [h]
        exact isCompact_univ.image eC.continuous)
    let instChC₀ : ChartedSpace (Coordinates 1) C₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph C (Coordinates 1) =>
          eC.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates 1) C
        chartAt := fun y =>
          eC.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates 1) (eC.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y =>
          ⟨chartAt (Coordinates 1) (eC.symm y), chart_mem_atlas _ _, rfl⟩ }
    have instManC₀ : IsManifold (ComplexModel 1) ω C₀ := homeo_induced_complex_manifold eqC
    have ⟨heC_md, heCs_md⟩ := mdifferentiable_of_induced_chart (m := 1) eqC
    have hchartC_app : ∀ p q : C₀,
        chartAt (Coordinates 1) p q = chartAt (Coordinates 1) (eC.symm p) (eC.symm q) :=
      fun _ _ => rfl
    have hchartC_src : ∀ p : C₀,
        (chartAt (Coordinates 1) p).source = eC '' (chartAt (Coordinates 1) (eC.symm p)).source := by
      intro p
      ext q
      simp only [Set.mem_image]
      constructor
      · intro hq
        exact ⟨eC.symm q, hq.2, eC.apply_symm_apply q⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨trivial, by simpa using hx⟩
    have hchartC_img : ∀ (p : C₀) (S : Set C),
        chartAt (Coordinates 1) p '' (eC '' S) = chartAt (Coordinates 1) (eC.symm p) '' S := by
      intro p S
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp [hchartC_app]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨eC x, ⟨x, hx, rfl⟩, by simp [hchartC_app]⟩
    have hcanC : ∀ p q : C₀, ∀ z : Coordinates 1,
        canonicalTransition p q z = canonicalTransition (eC.symm p) (eC.symm q) z := by
      intro p q z
      unfold canonicalTransition
      have hfun : (fun w => chartAt (Coordinates 1) q ((chartAt (Coordinates 1) p).symm w)) =
          fun w => chartAt (Coordinates 1) (eC.symm q)
            ((chartAt (Coordinates 1) (eC.symm p)).symm w) := by
        funext w
        change chartAt (Coordinates 1) (eC.symm q)
          (eC.symm (eC ((chartAt (Coordinates 1) (eC.symm p)).symm w))) = _
        simp
      rw [hfun]
    let forms₀ : Fin r → LocalSection 1 C₀ := fun i p z => forms i (eC.symm p) z
    have hforms₀ : IsGenusBasis forms₀ := by
      refine ⟨?_, ?_⟩
      · intro i
        refine ⟨?_, ?_⟩
        · intro p
          dsimp only
          rw [hchartC_src, hchartC_img]
          exact (hforms.1 i).1 (eC.symm p)
        · intro p q y hy
          dsimp only at hy
          rw [hchartC_src, hchartC_src] at hy
          rcases hy with ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
          have hxx' : x' = x := eC.injective heq
          rw [hxx'] at hx'
          simpa [forms₀, hchartC_app, hcanC] using
            (hforms.1 i).2 (eC.symm p) (eC.symm q) x ⟨hx, hx'⟩
      · intro h₀ hh₀
        let h : LocalSection 1 C := fun p z => h₀ (eC p) z
        have hh : IsSection (fun p : C => (chartAt (Coordinates 1) p).source)
            canonicalTransition h := by
          refine ⟨?_, ?_⟩
          · intro p
            have himg : chartAt (Coordinates 1) p '' (chartAt (Coordinates 1) p).source =
                chartAt (Coordinates 1) (eC p) '' (chartAt (Coordinates 1) (eC p)).source := by
              rw [hchartC_src, hchartC_img]
              simp
            rw [himg]
            exact hh₀.1 (eC p)
          · intro p q x hx
            have hx₀ : eC x ∈ (chartAt (Coordinates 1) (eC p)).source ∩
                (chartAt (Coordinates 1) (eC q)).source := by
              rw [hchartC_src, hchartC_src]
              exact ⟨⟨x, by simpa using hx.1, rfl⟩, ⟨x, by simpa using hx.2, rfl⟩⟩
            have hsec := hh₀.2 (eC p) (eC q) (eC x) hx₀
            simpa [h, hchartC_app, hcanC] using hsec
        obtain ⟨coeff, hcoeff, huniq⟩ := hforms.2 h hh
        refine ⟨coeff, ?_, ?_⟩
        · intro p z hz
          dsimp only at hz
          rw [hchartC_src, hchartC_img] at hz
          simpa [h, forms₀, combine] using hcoeff (eC.symm p) z hz
        · intro coeff' hcoeff'
          apply huniq
          intro p z hz
          have hz₀ : z ∈ chartAt (Coordinates 1) (eC p) ''
              (chartAt (Coordinates 1) (eC p)).source := by
            rw [hchartC_src, hchartC_img]
            simpa using hz
          simpa [h, forms₀, combine] using hcoeff' (eC p) z hz₀
    let f₀ : C₀ → X₀ := fun y => eX (f (eC.symm y))
    have hf₀_md : MDifferentiable (ComplexModel 1) (ComplexModel n) f₀ :=
      heX_md.comp (hf_md.comp heCs_md)
    have hf₀_nc : ∃ x y : C₀, f₀ x ≠ f₀ y := by
      obtain ⟨x, y, hxy⟩ := hf_nc
      refine ⟨eC x, eC y, fun heq => hxy ?_⟩
      exact eX.injective (by simpa [f₀] using heq)
    have hf₀_van : ∀ y : C₀, atPoint (combine a₀ c) (f₀ y) = 0 := by
      intro y
      have hvan := hf_van (eC.symm y)
      simpa [f₀, atPoint, combine, a, hchartX_app] using hvan
    obtain ⟨coeff, hZ₀_fin, hZ₀_simple⟩ :=
      h2 n hn X₀ U₀ L₀ hU₀ hL₀ m d s₀ hm hd hva₀ C₀ f₀ hf₀_md hf₀_nc
    refine ⟨coeff, ?_, ?_, ?_⟩
    · have hZ_eq : {x : C | atPoint (combine s coeff) (f x) = 0} =
          eC ⁻¹' {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0} := by
        ext x
        simp [f₀, atPoint, combine, s₀, hchartX_app]
      rw [hZ_eq]
      exact hZ₀_fin.preimage eC.injective.injOn
    · intro x hx
      have hx₀ : eC x ∈ {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0} := by
        simpa [f₀, atPoint, combine, s₀, hchartX_app] using hx
      have hg₀ := hZ₀_simple (eC x) hx₀
      have hcomp :
          (fun y : C₀ =>
            combine s₀ coeff (f₀ (eC x)) (chartAt (Coordinates n) (f₀ (eC x)) (f₀ y))) =
          (fun y : C =>
            combine s coeff (f x) (chartAt (Coordinates n) (f x) (f y))) ∘ eC.symm := by
        funext y
        simp [f₀, combine, s₀, hchartX_app]
      exact mfderiv_ne_zero_of_comp_homeo eC heC_md heCs_md hcomp x hg₀
    · have hZ_equiv : {x : C | atPoint (combine s coeff) (f x) = 0} ≃
          {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0} :=
        { toFun := fun x => ⟨eC x.1, by simpa [f₀, atPoint, combine, s₀, hchartX_app] using x.2⟩
          invFun := fun y => ⟨eC.symm y.1, by
            have hy := y.2
            simpa [f₀, atPoint, combine, s₀, hchartX_app] using hy⟩
          left_inv := fun x => Subtype.ext (eC.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eC.apply_symm_apply y.1) }
      rw [Nat.card_congr hZ_equiv]
      by_contra hnot
      let e := Nat.card {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0}
      have hlt : 2 * (r : ℝ) - 2 < ε * (e : ℝ) := lt_of_not_ge hnot
      let j := Nat.pair r e
      have hunp : Nat.unpair j = (r, e) := Nat.unpair_pair r e
      have hbad_eq : bad j = Classical.choose (hpoly r e hlt) := by
        dsimp only [bad]
        rw [hunp]
        exact dif_pos hlt
      have hP_eval : MvPolynomial.eval c (Classical.choose (hpoly r e hlt)) ≠ 0 := by
        rw [← hbad_eq]
        exact hbad j
      have hspec := Classical.choose_spec (hpoly r e hlt)
      exact hspec.2.2 c hc hP_eval C₀ forms₀ hforms₀ f₀ hf₀_md hf₀_nc hf₀_van
        coeff hZ₀_fin hZ₀_simple rfl

end OMA.R_arxiv_2412_01811_R2
