import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Standalone Mathlib-only proof of
`PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2`:
Locally finite 3D PL cell-diagram assembly.

Given PL 3-manifolds `M₁, M₂` and a locally finite 3-dimensional PL cell diagram covering `M₁`
with matching face/boundary/intersection incidence on `M₁` and `M₂`, we assemble a continuous
injective locally piecewise-affine map `f : M₁ → M₂` sending each source cell onto the
corresponding target cell by:
1. Compact H-polytope & pointwise piecewise-affine calculus (`HP`, `PA`), including finite
   polyhedral restriction, composition, and locally finite closed pasting;
2. Alexander radial cone extension on `stdSimplex ℝ (Fin (d + 1))` (`d ≥ 1`), extending any
   continuous bijective piecewise-affine map `b : ∂Δ_d → ∂Δ_d` to a continuous bijective
   piecewise-affine map `B : Δ_d → Δ_d` with explicit cone H-polytopes on each coordinate sector;
3. 4-stage skeleton induction (`k = 0, 1, 2, 3, 4`) pasting cell extensions along boundaries.
-/

open Set Topology Filter
open scoped Manifold Topology

section CellDiagramAssembly

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev V (d : ℕ) := Fin (d + 1) → ℝ
private abbrev Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1))
private abbrev bd (d : ℕ) := {x ∈ Δ d | ∃ i, x i = 0}

private def HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) : Prop :=
  IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}

private def PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
    (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

private def Emb {M : Type} [TopologicalSpace M] (a : ChartedSpace E3 M) (d : ℕ)
    (α : V d → M) : Prop :=
  let c := a.chartAt
  ContinuousOn α (Δ d) ∧ (∀ x ∈ Δ d, PA (c (α x) ∘ α) (Δ d) x) ∧
  ∃ α' : M → V d, LeftInvOn α' α (Δ d) ∧
    ∀ y ∈ α '' Δ d, PA (α' ∘ (c y).symm) ((c y).symm ⁻¹' (α '' Δ d)) (c y y)

section PolytopeCalculus

variable {A B C' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C'] [NormedSpace ℝ C']

private lemma hp_inter {K L : Set A} (hK : HP K) (hL : HP L) : HP (K ∩ L) := by
  obtain ⟨hKc, k₁, l₁, c₁, rfl⟩ := hK
  obtain ⟨hLc, k₂, l₂, c₂, rfl⟩ := hL
  refine ⟨hKc.inter_right hLc.isClosed, k₁ + k₂,
    fun i => Sum.elim l₁ l₂ (finSumFinEquiv.symm i),
    fun i => Sum.elim c₁ c₂ (finSumFinEquiv.symm i), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ i
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ => simpa [hi] using h1 i₁
    | inr i₂ => simpa [hi] using h2 i₂
  · intro h
    refine ⟨fun i₁ => ?_, fun i₂ => ?_⟩
    · simpa using h (finSumFinEquiv (Sum.inl i₁))
    · simpa using h (finSumFinEquiv (Sum.inr i₂))

private lemma hp_inter_preimage [FiniteDimensional ℝ A] {K : Set A} {L : Set B}
    (hK : HP K) (hL : HP L) (F : A →ᵃ[ℝ] B) : HP (K ∩ F ⁻¹' L) := by
  obtain ⟨hKc, k₁, l₁, c₁, rfl⟩ := hK
  obtain ⟨hLc, k₂, l₂, c₂, rfl⟩ := hL
  have hFcont : Continuous F := F.continuous_of_finiteDimensional
  have hFlin : ∀ x : A, F x = F.linear x + F 0 := fun x => by
    simpa [vadd_eq_add] using F.map_vadd 0 x
  refine ⟨hKc.inter_right (hLc.isClosed.preimage hFcont), k₁ + k₂,
    fun i => Sum.elim l₁ (fun j => (l₂ j).comp F.linear) (finSumFinEquiv.symm i),
    fun i => Sum.elim c₁ (fun j => c₂ j - l₂ j (F 0)) (finSumFinEquiv.symm i), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ i
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ => simpa [hi] using h1 i₁
    | inr i₂ =>
      simp only [Sum.elim_inr, LinearMap.comp_apply]
      have h := h2 i₂
      rw [hFlin x, map_add] at h
      linarith
  · intro h
    refine ⟨fun i₁ => ?_, fun i₂ => ?_⟩
    · simpa using h (finSumFinEquiv (Sum.inl i₁))
    · have hi := h (finSumFinEquiv (Sum.inr i₂))
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, LinearMap.comp_apply] at hi
      rw [hFlin x, map_add]
      linarith

private lemma hp_basis_box [FiniteDimensional ℝ A] (a : A) {r : ℝ} (_hr : 0 ≤ r) :
    let b := Module.finBasis ℝ A
    HP {x : A | ∀ i, b.repr x i ≤ b.repr a i + r ∧ -(b.repr x i) ≤ -(b.repr a i) + r} := by
  intro b
  let e : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hset : {x : A | ∀ i, b.repr x i ≤ b.repr a i + r ∧ -(b.repr x i) ≤ -(b.repr a i) + r} =
      e.symm '' Set.pi Set.univ (fun i => Set.Icc (b.repr a i - r) (b.repr a i + r)) := by
    ext x
    constructor
    · intro hx
      refine ⟨e x, fun i _ => ?_, e.symm_apply_apply x⟩
      change b.repr x i ∈ Set.Icc (b.repr a i - r) (b.repr a i + r)
      exact ⟨by linarith [(hx i).2], (hx i).1⟩
    · rintro ⟨y, hy, rfl⟩ i
      have hyi := hy i (mem_univ i)
      have heq : b.repr (e.symm y) i = y i := by
        change e (e.symm y) i = y i
        rw [e.apply_symm_apply]
      rw [heq]
      exact ⟨hyi.2, by linarith [hyi.1]⟩
  have hcomp : IsCompact
      {x : A | ∀ i, b.repr x i ≤ b.repr a i + r ∧ -(b.repr x i) ≤ -(b.repr a i) + r} := by
    rw [hset]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image e.symm.continuous
  let n := Module.finrank ℝ A
  let coord (i : Fin n) : A →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
  refine ⟨hcomp, n + n,
    fun j => Sum.elim coord (fun i => -(coord i)) (finSumFinEquiv.symm j),
    fun j => Sum.elim (fun i => b.repr a i + r) (fun i => -(b.repr a i) + r)
      (finSumFinEquiv.symm j), ?_⟩
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx j
    cases hj : finSumFinEquiv.symm j with
    | inl i => simpa [hj, coord, b.equivFun_apply] using (hx i).1
    | inr i => simpa [hj, coord, b.equivFun_apply] using (hx i).2
  · intro hx i
    have h1 := hx (finSumFinEquiv (Sum.inl i))
    have h2 := hx (finSumFinEquiv (Sum.inr i))
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, coord,
      LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply, LinearMap.proj_apply,
      LinearMap.neg_apply] at h1 h2
    exact ⟨h1, h2⟩

private lemma hp_singleton [FiniteDimensional ℝ A] (a : A) : HP ({a} : Set A) := by
  let b := Module.finBasis ℝ A
  have heq : ({a} : Set A) =
      {x : A | ∀ i, b.repr x i ≤ b.repr a i + 0 ∧ -(b.repr x i) ≤ -(b.repr a i) + 0} := by
    ext x
    simp only [mem_singleton_iff, mem_ofPred_eq, add_zero, neg_le_neg_iff]
    constructor
    · rintro rfl i
      exact ⟨le_rfl, le_rfl⟩
    · intro h
      apply b.repr.injective
      ext i
      exact le_antisymm (h i).1 (h i).2
  rw [heq]
  exact hp_basis_box a le_rfl

private lemma exists_hp_mem_nhds_subset [FiniteDimensional ℝ A] {a : A} {U : Set A}
    (hU : U ∈ 𝓝 a) : ∃ K : Set A, HP K ∧ K ∈ 𝓝 a ∧ K ⊆ U := by
  let b := Module.finBasis ℝ A
  let e : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e a) := by
    have hc : ContinuousAt e.symm (e a) := e.symm.continuous.continuousAt
    exact hc.preimage_mem_nhds (by simpa [e.symm_apply_apply] using hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  let K : Set A :=
    {x : A | ∀ i, b.repr x i ≤ b.repr a i + r' ∧ -(b.repr x i) ≤ -(b.repr a i) + r'}
  refine ⟨K, hp_basis_box a hr'.le, ?_, ?_⟩
  · have hopen : IsOpen {x : A | ∀ i, b.repr x i < b.repr a i + r' ∧
        -(b.repr x i) < -(b.repr a i) + r'} := by
      have heq : {x : A | ∀ i, b.repr x i < b.repr a i + r' ∧
            -(b.repr x i) < -(b.repr a i) + r'} =
          ⋂ i, ({x : A | e x i < b.repr a i + r'} ∩ {x : A | -(e x i) < -(b.repr a i) + r'}) := by
        ext x
        simp [e, Module.Basis.equivFun_apply]
      rw [heq]
      refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
      · exact isOpen_lt ((continuous_apply i).comp e.continuous) continuous_const
      · exact isOpen_lt ((continuous_apply i).comp e.continuous).neg continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds fun i => ⟨by linarith, by linarith⟩) ?_
    intro x hx i
    exact ⟨(hx i).1.le, (hx i).2.le⟩
  · intro x hx
    have hdist : dist (e x) (e a) < r := by
      rw [dist_pi_lt_iff hr]
      intro i
      rw [Real.dist_eq, abs_lt]
      have h1 := (hx i).1
      have h2 := (hx i).2
      change e x i ≤ e a i + r' at h1
      change -(e x i) ≤ -(e a i) + r' at h2
      dsimp only [r'] at h1 h2
      constructor <;> linarith
    have hmem := hball hdist
    simpa [e.symm_apply_apply] using hmem

private lemma pa_congr {f g : A → B} {s : Set A} {x : A}
    (hf : PA f s x) (hfg : EqOn f g s) : PA g s x := by
  obtain ⟨m, C, F, hC, hmem⟩ := hf
  exact ⟨m, C, F, fun i => ⟨(hC i).1, (hC i).2.1,
    fun y hy => (hfg ((hC i).2.1 hy)).symm.trans ((hC i).2.2 hy)⟩, hmem⟩

private lemma pa_congr_of_nhdsWithin [FiniteDimensional ℝ A] {f g : A → B} {s : Set A} {x : A}
    (hf : PA f s x) (hfg : f =ᶠ[𝓝[s] x] g) : PA g s x := by
  obtain ⟨m, C, F, hC, hmem⟩ := hf
  obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp hfg
  obtain ⟨K, hK, hKnhds, hKU⟩ := exists_hp_mem_nhds_subset (hUopen.mem_nhds hxU)
  refine ⟨m, fun i => C i ∩ K, F, fun i => ⟨hp_inter (hC i).1 hK, inter_subset_left.trans (hC i).2.1,
    fun y hy => ?_⟩, ?_⟩
  · have heq : f y = g y := hUsub ⟨hKU hy.2, (hC i).2.1 hy.1⟩
    exact heq.symm.trans ((hC i).2.2 hy.1)
  · have hu : (⋃ i, C i ∩ K) = (⋃ i, C i) ∩ K := by
      ext y
      simp
    rw [hu]
    exact Filter.inter_mem hmem (mem_nhdsWithin_of_mem_nhds hKnhds)

private lemma pa_mono_of_mem_nhdsWithin [FiniteDimensional ℝ A] {f : A → B} {s t : Set A} {x : A}
    (hf : PA f s x) (hts : t ⊆ s) (ht : t ∈ 𝓝[s] x) : PA f t x := by
  obtain ⟨m, C, F, hC, hmem⟩ := hf
  obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp ht
  obtain ⟨K, hK, hKnhds, hKU⟩ := exists_hp_mem_nhds_subset (hUopen.mem_nhds hxU)
  refine ⟨m, fun i => C i ∩ K, F, fun i => ⟨hp_inter (hC i).1 hK, ?_,
    (hC i).2.2.mono inter_subset_left⟩, ?_⟩
  · intro y hy
    exact hUsub ⟨hKU hy.2, (hC i).2.1 hy.1⟩
  · have hu : (⋃ i, C i ∩ K) = (⋃ i, C i) ∩ K := by
      ext y
      simp
    rw [hu]
    exact Filter.inter_mem (nhdsWithin_mono x hts hmem) (mem_nhdsWithin_of_mem_nhds hKnhds)

private lemma pa_of_subset_of_mem_nhdsWithin [FiniteDimensional ℝ A] {f : A → B}
    {s t : Set A} {x : A} (hf : PA f t x) (hts : t ⊆ s) (ht : t ∈ 𝓝[s] x) : PA f s x := by
  obtain ⟨m, C, F, hC, hmem⟩ := hf
  refine ⟨m, C, F, fun i => ⟨(hC i).1, (hC i).2.1.trans hts, (hC i).2.2⟩, ?_⟩
  obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp hmem
  obtain ⟨W, hWopen, hxW, hWsub⟩ := mem_nhdsWithin.mp ht
  refine mem_nhdsWithin.mpr ⟨U ∩ W, hUopen.inter hWopen, ⟨hxU, hxW⟩, ?_⟩
  intro y hy
  exact hUsub ⟨hy.1.1, hWsub ⟨hy.1.2, hy.2⟩⟩

private lemma pa_mono_of_hp_union {f : A → B} {s : Set A} {x : A}
    (hf : PA f s x) {r : ℕ} {D : Fin r → Set A} (hD : ∀ j, HP (D j) ∧ D j ⊆ s) :
    PA f (⋃ j, D j) x := by
  obtain ⟨m, C, F, hC, hmem⟩ := hf
  let e : Fin (m * r) ≃ Fin m × Fin r := finProdFinEquiv.symm
  refine ⟨m * r, fun q => C (e q).1 ∩ D (e q).2, fun q => F (e q).1, fun q =>
    ⟨hp_inter (hC (e q).1).1 (hD (e q).2).1,
      inter_subset_right.trans (subset_iUnion D (e q).2),
      (hC (e q).1).2.2.mono inter_subset_left⟩, ?_⟩
  have hsub : (⋃ j, D j) ⊆ s := iUnion_subset fun j => (hD j).2
  have hu : (⋃ q, C (e q).1 ∩ D (e q).2) = (⋃ i, C i) ∩ (⋃ j, D j) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨q, h1, h2⟩
      exact ⟨⟨(e q).1, h1⟩, ⟨(e q).2, h2⟩⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨e.symm (i, j), by simpa [e] using hi, by simpa [e] using hj⟩
  rw [hu]
  exact Filter.inter_mem (nhdsWithin_mono x hsub hmem) self_mem_nhdsWithin

private lemma pa_comp [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {f : A → B} {g : B → C'} {s : Set A} {t : Set B} {x : A}
    (hg : PA g t (f x)) (hf : PA f s x) (hfc : ContinuousWithinAt f s x)
    (hmaps : ∀ᶠ y in 𝓝[s] x, f y ∈ t) : PA (g ∘ f) s x := by
  obtain ⟨m, C, F, hC, hCmem⟩ := hf
  obtain ⟨n, D, G, hD, hDmem⟩ := hg
  have hpre : f ⁻¹' (⋃ j, D j) ∈ 𝓝[s] x := by
    obtain ⟨V, hVopen, hfxV, hVsub⟩ := mem_nhdsWithin.mp hDmem
    have hVpre : f ⁻¹' V ∈ 𝓝[s] x := hfc.preimage_mem_nhdsWithin (hVopen.mem_nhds hfxV)
    filter_upwards [hVpre, hmaps] with y hyV hyt
    exact hVsub ⟨hyV, hyt⟩
  obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp (Filter.inter_mem hCmem hpre)
  obtain ⟨K, hK, hKnhds, hKU⟩ := exists_hp_mem_nhds_subset (hUopen.mem_nhds hxU)
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine ⟨m * n, fun q => (C (e q).1 ∩ K) ∩ (F (e q).1) ⁻¹' (D (e q).2),
    fun q => (G (e q).2).comp (F (e q).1), fun q => ?_, ?_⟩
  · refine ⟨hp_inter_preimage (hp_inter (hC (e q).1).1 hK) (hD (e q).2).1 (F (e q).1),
      inter_subset_left.trans (inter_subset_left.trans (hC (e q).1).2.1), ?_⟩
    intro y hy
    have hfy : f y = F (e q).1 y := (hC (e q).1).2.2 hy.1.1
    change g (f y) = G (e q).2 (F (e q).1 y)
    rw [hfy]
    exact (hD (e q).2).2.2 hy.2
  · refine Filter.mem_of_superset (Filter.inter_mem hCmem (mem_nhdsWithin_of_mem_nhds hKnhds)) ?_
    rintro y ⟨hyC, hyK⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyC
    have hys : y ∈ s := (hC i).2.1 hi
    have hfyD : f y ∈ ⋃ j, D j := (hUsub ⟨hKU hyK, hys⟩).2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hfyD
    have hFij : F i y ∈ D j := by rwa [← (hC i).2.2 hi]
    exact mem_iUnion.mpr ⟨e.symm (i, j), by simpa [e] using ⟨⟨hi, hyK⟩, hFij⟩⟩

private lemma pa_of_finite_closed_union [FiniteDimensional ℝ A] {ι : Type*} [Finite ι]
    {K : ι → Set A} {f : A → B} {x : A}
    (hclosed : ∀ i, IsClosed (K i)) (hpa : ∀ i, x ∈ K i → PA f (K i) x) :
    PA f (⋃ i, K i) x := by
  classical
  let I : Type _ := {i : ι // x ∈ K i}
  have : Finite I := Subtype.finite
  have hchoice : ∀ i : I, ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ j, HP (C j) ∧ C j ⊆ K i.1 ∧ EqOn f (F j) (C j)) ∧ (⋃ j, C j) ∈ 𝓝[K i.1] x :=
    fun i => hpa i.1 i.2
  choose m C F hCF hCmem using hchoice
  have hopen_not : IsOpen (⋂ (i : ι) (_ : x ∉ K i), (K i)ᶜ) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => (hclosed i).isOpen_compl
  have hx_not : x ∈ ⋂ (i : ι) (_ : x ∉ K i), (K i)ᶜ := by
    simp
  have hopen_i : ∀ i : I, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ U ∩ K i.1 ⊆ ⋃ j, C i j :=
    fun i => mem_nhdsWithin.mp (hCmem i)
  choose U hUopen hxU hUsub using hopen_i
  let W : Set A := (⋂ (i : ι) (_ : x ∉ K i), (K i)ᶜ) ∩ (⋂ i : I, U i)
  have hWopen : IsOpen W := hopen_not.inter (isOpen_iInter_of_finite hUopen)
  have hxW : x ∈ W := ⟨hx_not, mem_iInter.mpr hxU⟩
  let SigI := Σ i : I, Fin (m i)
  have : Finite SigI := Finite.instSigma
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin SigI
  refine ⟨M, fun q => C (e.symm q).1 (e.symm q).2, fun q => F (e.symm q).1 (e.symm q).2,
    fun q => ⟨(hCF _ _).1, (hCF _ _).2.1.trans (subset_iUnion K _), (hCF _ _).2.2⟩, ?_⟩
  refine mem_nhdsWithin.mpr ⟨W, hWopen, hxW, ?_⟩
  rintro y ⟨hyW, hyU⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hyU
  have hxi : x ∈ K i := by
    by_contra hnot
    exact (mem_iInter₂.mp hyW.1 i hnot) hyi
  have hyUi : y ∈ U ⟨i, hxi⟩ := mem_iInter.mp hyW.2 ⟨i, hxi⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hUsub ⟨i, hxi⟩ ⟨hyUi, hyi⟩)
  refine mem_iUnion.mpr ⟨e ⟨⟨i, hxi⟩, j⟩, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact hj

end PolytopeCalculus

section RadialConeExtension

private noncomputable def bary (d : ℕ) : V d := fun _ => (1 : ℝ) / (d + 1 : ℝ)

private lemma bary_mem_Δ (d : ℕ) : bary d ∈ Δ d := by
  refine ⟨fun _ => by dsimp only [bary]; positivity, ?_⟩
  simp only [bary, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < d + 1 := by positivity
  push_cast
  field_simp [hpos.ne']

private lemma bary_notMem_bd (d : ℕ) : bary d ∉ bd d := by
  rintro ⟨_, i, hi⟩
  have hpos : (0 : ℝ) < (1 : ℝ) / (d + 1 : ℝ) := by positivity
  dsimp only [bary] at hi
  linarith

private def facet (d : ℕ) (j : Fin (d + 1)) : Set (V d) := {x ∈ Δ d | x j = 0}

private lemma bd_eq_iUnion_facet (d : ℕ) : bd d = ⋃ j : Fin (d + 1), facet d j := by
  ext x
  simp [bd, facet]

private lemma hp_Δ (d : ℕ) : HP (Δ d) := by
  let k := (d + 1) + 2
  let l : Fin k → V d →ₗ[ℝ] ℝ := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl j => -(LinearMap.proj j)
    | Sum.inr r => if r.1 = 0 then ∑ j : Fin (d + 1), LinearMap.proj j
        else -(∑ j : Fin (d + 1), LinearMap.proj j)
  let c : Fin k → ℝ := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl _ => 0
    | Sum.inr r => if r.1 = 0 then 1 else -1
  refine ⟨isCompact_stdSimplex ℝ (Fin (d + 1)), k, l, c, ?_⟩
  ext x
  simp only [Δ, stdSimplex, mem_ofPred_eq]
  constructor
  · rintro ⟨hnn, hsum⟩ i
    cases hi : finSumFinEquiv.symm i with
    | inl j =>
      simp only [l, c, hi, LinearMap.neg_apply, LinearMap.proj_apply]
      linarith [hnn j]
    | inr r =>
      by_cases hr : r.1 = 0
      · simp only [l, c, hi, hr, ↓reduceIte, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.proj_apply]
        linarith [hsum]
      · simp only [l, c, hi, hr, ↓reduceIte, LinearMap.neg_apply, LinearMap.coe_sum,
          Finset.sum_apply, LinearMap.proj_apply]
        linarith [hsum]
  · intro h
    refine ⟨fun j => ?_, le_antisymm ?_ ?_⟩
    · have hj := h (finSumFinEquiv (Sum.inl j))
      simp only [l, c, Equiv.symm_apply_apply, LinearMap.neg_apply, LinearMap.proj_apply] at hj
      linarith
    · have h0 := h (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))
      simpa [l, c] using h0
    · have h1 := h (finSumFinEquiv (Sum.inr ⟨1, by omega⟩))
      simp only [l, c, Equiv.symm_apply_apply, LinearMap.neg_apply, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.proj_apply, one_ne_zero, ↓reduceIte] at h1
      linarith

private lemma hp_facet (d : ℕ) (j : Fin (d + 1)) : HP (facet d j) := by
  have heq : facet d j = Δ d ∩ {x : V d | x j ≤ 0} := by
    ext x
    simp only [facet, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hx, hxj⟩
      exact ⟨hx, hxj.le⟩
    · rintro ⟨hx, hxj⟩
      exact ⟨hx, le_antisymm hxj (hx.1 j)⟩
  rw [heq]
  obtain ⟨hcomp, k, l, c, hΔ⟩ := hp_Δ d
  refine ⟨hcomp.inter_right (isClosed_le (continuous_apply j) continuous_const), k + 1,
    fun i => Sum.elim l (fun _ => LinearMap.proj j) (finSumFinEquiv.symm i),
    fun i => Sum.elim c (fun _ => 0) (finSumFinEquiv.symm i), ?_⟩
  rw [hΔ]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ i
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ => simpa [hi] using h1 i₁
    | inr _ => simpa [hi] using h2
  · intro h
    refine ⟨fun i₁ => by simpa using h (finSumFinEquiv (Sum.inl i₁)), ?_⟩
    simpa using h (finSumFinEquiv (Sum.inr 0))

private def sector (d : ℕ) (j : Fin (d + 1)) : Set (V d) := {y ∈ Δ d | ∀ i, y j ≤ y i}

private lemma hp_sector (d : ℕ) (j : Fin (d + 1)) : HP (sector d j) := by
  obtain ⟨hcomp, k, l, c, hΔ⟩ := hp_Δ d
  have hcl : IsClosed {y : V d | ∀ i, y j ≤ y i} := by
    have heq : {y : V d | ∀ i, y j ≤ y i} = ⋂ i : Fin (d + 1), {y : V d | y j ≤ y i} := by
      ext y; simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply j) (continuous_apply i)
  refine ⟨hcomp.inter_right hcl, k + (d + 1),
    fun q => Sum.elim l
      (fun i => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i : V d →ₗ[ℝ] ℝ))
      (finSumFinEquiv.symm q),
    fun q => Sum.elim c (fun _ => 0) (finSumFinEquiv.symm q), ?_⟩
  rw [sector, hΔ]
  ext y
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ q
    cases hq : finSumFinEquiv.symm q with
    | inl i₁ => simpa [hq] using h1 i₁
    | inr i₂ =>
      simp only [Sum.elim_inr, LinearMap.sub_apply, LinearMap.proj_apply]
      linarith [h2 i₂]
  · intro h
    refine ⟨fun i₁ => by simpa using h (finSumFinEquiv (Sum.inl i₁)), fun i₂ => ?_⟩
    have hi := h (finSumFinEquiv (Sum.inr i₂))
    simp only [Equiv.symm_apply_apply, Sum.elim_inr, LinearMap.sub_apply,
      LinearMap.proj_apply] at hi
    linarith

private def minCoord {d : ℕ} (y : V d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty y

private lemma minCoord_le {d : ℕ} (y : V d) (i : Fin (d + 1)) : minCoord y ≤ y i :=
  Finset.inf'_le y (Finset.mem_univ i)

private lemma exists_minCoord_eq {d : ℕ} (y : V d) : ∃ j : Fin (d + 1), y j = minCoord y := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
  exact ⟨j, hj.symm⟩

private lemma minCoord_eq_of_sector {d : ℕ} {j : Fin (d + 1)} {y : V d} (hy : y ∈ sector d j) :
    minCoord y = y j :=
  le_antisymm (minCoord_le y j) (Finset.le_inf' _ _ fun i _ => hy.2 i)

private lemma continuous_minCoord (d : ℕ) : Continuous (@minCoord d) := by
  have key : ∀ (s : Finset (Fin (d + 1))) (hs : s.Nonempty),
      Continuous (fun y : V d => s.inf' hs y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using continuous_apply a
      · have heq : (fun y : V d => (insert a s).inf' (Finset.insert_nonempty a s) y) =
            fun y => min (y a) (s.inf' hs y) := by
          ext y
          exact Finset.inf'_insert hs y
        rw [heq]
        exact (continuous_apply a).min (ih hs)
  exact key Finset.univ Finset.univ_nonempty

private def radParam {d : ℕ} (y : V d) : ℝ := 1 - (d + 1 : ℝ) * minCoord y

private lemma continuous_radParam (d : ℕ) : Continuous (@radParam d) :=
  continuous_const.sub (continuous_const.mul (continuous_minCoord d))

private lemma minCoord_nonneg_of_mem_Δ {d : ℕ} {y : V d} (hy : y ∈ Δ d) : 0 ≤ minCoord y :=
  Finset.le_inf' _ _ fun i _ => hy.1 i

private lemma radParam_nonneg_of_mem_Δ {d : ℕ} {y : V d} (hy : y ∈ Δ d) : 0 ≤ radParam y := by
  have hsum : ∑ _i : Fin (d + 1), minCoord y ≤ ∑ i : Fin (d + 1), y i :=
    Finset.sum_le_sum fun i _ => minCoord_le y i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hy.2] at hsum
  push_cast at hsum
  simp only [radParam]
  linarith

private lemma radParam_eq_zero_iff {d : ℕ} {y : V d} (hy : y ∈ Δ d) :
    radParam y = 0 ↔ y = bary d := by
  constructor
  · intro h0
    have hμ : minCoord y = (1 : ℝ) / (d + 1 : ℝ) := by
      have hpos : (0 : ℝ) < d + 1 := by positivity
      simp only [radParam] at h0
      field_simp [hpos.ne']
      linarith
    have hsum : ∑ i : Fin (d + 1), (y i - minCoord y) = 0 := by
      rw [Finset.sum_sub_distrib, hy.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hμ]
      have hpos : (0 : ℝ) < d + 1 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hpos.ne']
      ring
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sub_nonneg.mpr (minCoord_le y j)).mp hsum i (Finset.mem_univ i)
    dsimp only [bary]
    linarith
  · rintro rfl
    have hμ : minCoord (bary d) = (1 : ℝ) / (d + 1 : ℝ) := by
      apply le_antisymm (minCoord_le (bary d) 0)
      exact Finset.le_inf' _ _ fun _ _ => le_rfl
    have hpos : (0 : ℝ) < d + 1 := by positivity
    simp only [radParam, hμ]
    field_simp [hpos.ne']
    ring

private lemma radParam_pos_of_ne_bary {d : ℕ} {y : V d} (hy : y ∈ Δ d) (hne : y ≠ bary d) :
    0 < radParam y :=
  lt_of_le_of_ne (radParam_nonneg_of_mem_Δ hy) (Ne.symm (mt (radParam_eq_zero_iff hy).mp hne))

private lemma minCoord_eq_zero_of_mem_bd {d : ℕ} {x : V d} (hx : x ∈ bd d) : minCoord x = 0 := by
  obtain ⟨hΔ, i, hi⟩ := hx
  exact le_antisymm (hi ▸ minCoord_le x i) (minCoord_nonneg_of_mem_Δ hΔ)

private lemma radParam_eq_one_of_mem_bd {d : ℕ} {x : V d} (hx : x ∈ bd d) : radParam x = 1 := by
  simp [radParam, minCoord_eq_zero_of_mem_bd hx]

private noncomputable def radProj {d : ℕ} (y : V d) : V d :=
  (radParam y)⁻¹ • (y - ((d + 1 : ℝ) * minCoord y) • bary d)

private lemma radProj_apply {d : ℕ} (y : V d) (i : Fin (d + 1)) :
    radProj y i = (radParam y)⁻¹ * (y i - minCoord y) := by
  have hpos : (0 : ℝ) < d + 1 := by positivity
  simp only [radProj, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bary]
  have hc : (d + 1 : ℝ) * minCoord y * (1 / (d + 1 : ℝ)) = minCoord y := by
    field_simp [hpos.ne']
  rw [hc]

private lemma radProj_mem_bd {d : ℕ} {y : V d} (hy : y ∈ Δ d) (hne : y ≠ bary d) :
    radProj y ∈ bd d := by
  have ht : 0 < radParam y := radParam_pos_of_ne_bary hy hne
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [radProj_apply]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (minCoord_le y i))
  · simp only [radProj_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hy.2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact inv_mul_cancel₀ ht.ne'
  · obtain ⟨j, hj⟩ := exists_minCoord_eq y
    refine ⟨j, ?_⟩
    rw [radProj_apply, hj, sub_self, mul_zero]

private lemma radProj_mem_facet {d : ℕ} {j : Fin (d + 1)} {y : V d} (hy : y ∈ sector d j)
    (hne : y ≠ bary d) : radProj y ∈ facet d j := by
  refine ⟨(radProj_mem_bd hy.1 hne).1, ?_⟩
  rw [radProj_apply, minCoord_eq_of_sector hy, sub_self, mul_zero]

private lemma rad_reconstruct {d : ℕ} {y : V d} (hy : y ∈ Δ d) (hne : y ≠ bary d) :
    ((d + 1 : ℝ) * minCoord y) • bary d + radParam y • radProj y = y := by
  have ht : radParam y ≠ 0 := (radParam_pos_of_ne_bary hy hne).ne'
  simp only [radProj, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]

private lemma rad_point_props {d : ℕ} {s : ℝ} {x : V d} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hx : x ∈ bd d) :
    let w := (1 - s) • bary d + s • x
    w ∈ Δ d ∧ w ≠ bary d ∧ minCoord w = (1 - s) / (d + 1 : ℝ) ∧
      radParam w = s ∧ radProj w = x := by
  intro w
  have hpos : (0 : ℝ) < d + 1 := by positivity
  have hwΔ : w ∈ Δ d := by
    refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ (1 - s) * bary d i + s * x i
      have h1 : 0 ≤ (1 - s) * bary d i := mul_nonneg (sub_nonneg.mpr hs1) ((bary_mem_Δ d).1 i)
      have h2 : 0 ≤ s * x i := mul_nonneg hs0.le (hx.1.1 i)
      linarith
    · simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (bary_mem_Δ d).2, hx.1.2]
      ring
  have hμ : minCoord w = (1 - s) / (d + 1 : ℝ) := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := hx.2
      have hle := minCoord_le w j
      have hwj : w j = (1 - s) / (d + 1 : ℝ) := by
        simp [w, bary, hj]
        ring
      linarith
    · refine Finset.le_inf' _ _ fun i _ => ?_
      change (1 - s) / (d + 1 : ℝ) ≤ (1 - s) * (1 / (d + 1 : ℝ)) + s * x i
      have h2 : 0 ≤ s * x i := mul_nonneg hs0.le (hx.1.1 i)
      linarith [show (1 - s) * (1 / (d + 1 : ℝ)) = (1 - s) / (d + 1 : ℝ) by ring]
  have ht : radParam w = s := by
    simp only [radParam, hμ]
    field_simp [hpos.ne']
    ring
  have hne : w ≠ bary d := by
    intro heq
    have := (radParam_eq_zero_iff hwΔ).mpr heq
    linarith
  have hπ : radProj w = x := by
    funext i
    rw [radProj_apply, ht, hμ]
    change s⁻¹ * ((1 - s) * (1 / (d + 1 : ℝ)) + s * x i - (1 - s) / (d + 1 : ℝ)) = x i
    have hsimp : (1 - s) * (1 / (d + 1 : ℝ)) + s * x i - (1 - s) / (d + 1 : ℝ) = s * x i := by
      ring
    rw [hsimp, inv_mul_cancel_left₀ hs0.ne']
  exact ⟨hwΔ, hne, hμ, ht, hπ⟩

private noncomputable def radialCone (d : ℕ) (b : V d → V d) (y : V d) : V d :=
  by
    classical
    exact if y = bary d then bary d else ((d + 1 : ℝ) * minCoord y) • bary d + radParam y • b (radProj y)

private lemma radialCone_bary (d : ℕ) (b : V d → V d) : radialCone d b (bary d) = bary d := by
  classical
  simp [radialCone]

private lemma radialCone_of_ne (d : ℕ) (b : V d → V d) {y : V d} (hne : y ≠ bary d) :
    radialCone d b y = ((d + 1 : ℝ) * minCoord y) • bary d + radParam y • b (radProj y) := by
  classical
  simp [radialCone, hne]

private lemma radialCone_eqOn_bd (d : ℕ) (b : V d → V d) : EqOn (radialCone d b) b (bd d) := by
  intro x hx
  have hne : x ≠ bary d := fun heq => bary_notMem_bd d (heq ▸ hx)
  rw [radialCone_of_ne d b hne, minCoord_eq_zero_of_mem_bd hx, radParam_eq_one_of_mem_bd hx]
  have hπ : radProj x = x := by
    funext i
    rw [radProj_apply, minCoord_eq_zero_of_mem_bd hx, radParam_eq_one_of_mem_bd hx]
    simp
  rw [hπ]
  simp

private lemma radialCone_bijOn (d : ℕ) {b : V d → V d} (hb : BijOn b (bd d) (bd d)) :
    BijOn (radialCone d b) (Δ d) (Δ d) := by
  classical
  let b' : V d → V d := Function.invFunOn b (bd d)
  have hinv : InvOn b' b (bd d) (bd d) := hb.invOn_invFunOn
  have hmaps : MapsTo (radialCone d b) (Δ d) (Δ d) := by
    intro y hy
    by_cases hne : y = bary d
    · rw [hne, radialCone_bary]
      exact bary_mem_Δ d
    · rw [radialCone_of_ne d b hne]
      have ht0 : 0 < radParam y := radParam_pos_of_ne_bary hy hne
      have ht1 : radParam y ≤ 1 := by
        simp only [radParam]
        have h1 : 0 ≤ (d + 1 : ℝ) * minCoord y :=
          mul_nonneg (by positivity) (minCoord_nonneg_of_mem_Δ hy)
        linarith
      have h1 : (d + 1 : ℝ) * minCoord y = 1 - radParam y := by simp [radParam]
      rw [h1]
      exact (rad_point_props ht0 ht1 (hb.mapsTo (radProj_mem_bd hy hne))).1
  have hmaps' : MapsTo (radialCone d b') (Δ d) (Δ d) := by
    intro y hy
    by_cases hne : y = bary d
    · rw [hne, radialCone_bary]
      exact bary_mem_Δ d
    · rw [radialCone_of_ne d b' hne]
      have ht0 : 0 < radParam y := radParam_pos_of_ne_bary hy hne
      have ht1 : radParam y ≤ 1 := by
        simp only [radParam]
        have h1 : 0 ≤ (d + 1 : ℝ) * minCoord y :=
          mul_nonneg (by positivity) (minCoord_nonneg_of_mem_Δ hy)
        linarith
      have h1 : (d + 1 : ℝ) * minCoord y = 1 - radParam y := by simp [radParam]
      rw [h1]
      exact (rad_point_props ht0 ht1 (hb.surjOn.mapsTo_invFunOn (radProj_mem_bd hy hne))).1
  have hleft : LeftInvOn (radialCone d b') (radialCone d b) (Δ d) := by
    intro y hy
    by_cases hne : y = bary d
    · rw [hne, radialCone_bary, radialCone_bary]
    · have ht0 : 0 < radParam y := radParam_pos_of_ne_bary hy hne
      have ht1 : radParam y ≤ 1 := by
        simp only [radParam]
        have h1 : 0 ≤ (d + 1 : ℝ) * minCoord y :=
          mul_nonneg (by positivity) (minCoord_nonneg_of_mem_Δ hy)
        linarith
      have h1 : (d + 1 : ℝ) * minCoord y = 1 - radParam y := by simp [radParam]
      have hπ := radProj_mem_bd hy hne
      have hprops := rad_point_props ht0 ht1 (hb.mapsTo hπ)
      rw [radialCone_of_ne d b hne, h1, radialCone_of_ne d b' hprops.2.1,
        hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2, hinv.1 hπ]
      have hpos : (0 : ℝ) < d + 1 := by positivity
      have hmul : (d + 1 : ℝ) * ((1 - radParam y) / (d + 1 : ℝ)) = (d + 1 : ℝ) * minCoord y := by
        field_simp [hpos.ne']
        linarith
      rw [hmul, rad_reconstruct hy hne]
  have hright : RightInvOn (radialCone d b') (radialCone d b) (Δ d) := by
    intro y hy
    by_cases hne : y = bary d
    · rw [hne, radialCone_bary, radialCone_bary]
    · have ht0 : 0 < radParam y := radParam_pos_of_ne_bary hy hne
      have ht1 : radParam y ≤ 1 := by
        simp only [radParam]
        have h1 : 0 ≤ (d + 1 : ℝ) * minCoord y :=
          mul_nonneg (by positivity) (minCoord_nonneg_of_mem_Δ hy)
        linarith
      have h1 : (d + 1 : ℝ) * minCoord y = 1 - radParam y := by simp [radParam]
      have hπ := radProj_mem_bd hy hne
      have hprops := rad_point_props ht0 ht1 (hb.surjOn.mapsTo_invFunOn hπ)
      rw [radialCone_of_ne d b' hne, h1, radialCone_of_ne d b hprops.2.1,
        hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2, hinv.2 hπ]
      have hpos : (0 : ℝ) < d + 1 := by positivity
      have hmul : (d + 1 : ℝ) * ((1 - radParam y) / (d + 1 : ℝ)) = (d + 1 : ℝ) * minCoord y := by
        field_simp [hpos.ne']
        linarith
      rw [hmul, rad_reconstruct hy hne]
  exact ⟨hmaps, hleft.injOn, hright.surjOn hmaps'⟩

private lemma radialCone_continuousOn (d : ℕ) {b : V d → V d}
    (hb : MapsTo b (bd d) (bd d)) (hbc : ContinuousOn b (bd d)) :
    ContinuousOn (radialCone d b) (Δ d) := by
  intro y hy
  by_cases hne : y = bary d
  · subst hne
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hcont_t : ContinuousAt (@radParam d) (bary d) := (continuous_radParam d).continuousAt
    have ht0 : radParam (bary d) = 0 := (radParam_eq_zero_iff (bary_mem_Δ d)).mpr rfl
    obtain ⟨δ, hδ, hδt⟩ := Metric.continuousAt_iff.mp hcont_t ε hε
    refine ⟨δ, hδ, fun z hz hzd => ?_⟩
    rw [radialCone_bary]
    by_cases hzb : z = bary d
    · simpa [hzb, radialCone_bary] using hε
    · rw [radialCone_of_ne d b hzb, dist_eq_norm]
      have hsub : ((d + 1 : ℝ) * minCoord z) • bary d + radParam z • b (radProj z) - bary d =
          radParam z • (b (radProj z) - bary d) := by
        have h1 : (d + 1 : ℝ) * minCoord z = 1 - radParam z := by simp [radParam]
        rw [h1, sub_smul, one_smul, smul_sub]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (radParam_nonneg_of_mem_Δ hz)]
      have hbound : ‖b (radProj z) - bary d‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hbmem := (hb (radProj_mem_bd hz hzb)).1
        have hbi0 : 0 ≤ b (radProj z) i := hbmem.1 i
        have hbi1 : b (radProj z) i ≤ 1 := by
          have := Finset.single_le_sum (f := b (radProj z)) (fun j _ => hbmem.1 j) (Finset.mem_univ i)
          linarith [hbmem.2]
        have hci0 : 0 ≤ bary d i := (bary_mem_Δ d).1 i
        have hci1 : bary d i ≤ 1 := by
          have := Finset.single_le_sum (f := bary d) (fun j _ => (bary_mem_Δ d).1 j) (Finset.mem_univ i)
          linarith [(bary_mem_Δ d).2]
        rw [Real.norm_eq_abs, abs_le]
        change -(1 : ℝ) ≤ b (radProj z) i - bary d i ∧ b (radProj z) i - bary d i ≤ 1
        constructor <;> linarith
      have htlt : radParam z < ε := by
        have := hδt hzd
        rw [ht0, Real.dist_eq, sub_zero, abs_of_nonneg (radParam_nonneg_of_mem_Δ hz)] at this
        exact this
      nlinarith [radParam_nonneg_of_mem_Δ hz]
  · have hopen : {z : V d | z ≠ bary d} ∈ 𝓝 y := isOpen_ne.mem_nhds hne
    have hev : (fun z => ((d + 1 : ℝ) * minCoord z) • bary d + radParam z • b (radProj z))
        =ᶠ[𝓝[Δ d] y] radialCone d b := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hopen] with z hz
      exact (radialCone_of_ne d b hz).symm
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev.symm (radialCone_of_ne d b hne)
    have htne : radParam y ≠ 0 := (radParam_pos_of_ne_bary hy hne).ne'
    have hπcont : ContinuousWithinAt (@radProj d) (Δ d) y := by
      unfold radProj
      have h1 : ContinuousAt (fun z : V d => (radParam z)⁻¹) y :=
        (continuous_radParam d).continuousAt.inv₀ htne
      have h2 : ContinuousAt (fun z : V d => z - ((d + 1 : ℝ) * minCoord z) • bary d) y :=
        continuousAt_id.sub ((continuousAt_const.mul (continuous_minCoord d).continuousAt).smul continuousAt_const)
      exact (h1.smul h2).continuousWithinAt
    have hmaps_bd : ∀ᶠ z in 𝓝[Δ d] y, radProj z ∈ bd d := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with z hz hzne
      exact radProj_mem_bd hz hzne
    have hcomp : ContinuousWithinAt (b ∘ @radProj d) (Δ d) y :=
      (hbc (radProj y) (radProj_mem_bd hy hne)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hπcont.tendsto hmaps_bd)
    have hleft : ContinuousWithinAt (fun z : V d => ((d + 1 : ℝ) * minCoord z) • bary d) (Δ d) y :=
      ((continuous_const.mul (continuous_minCoord d)).smul continuous_const).continuousWithinAt
    exact hleft.add ((continuous_radParam d).continuousWithinAt.smul hcomp)

private lemma radialCone_pa (d : ℕ) (hd : 0 < d) {b : V d → V d}
    (hb : ∀ x ∈ bd d, PA b (bd d) x) : ∀ y ∈ Δ d, PA (radialCone d b) (Δ d) y := by
  have hbd_comp : IsCompact (bd d) := by
    rw [bd_eq_iUnion_facet]
    exact isCompact_iUnion fun j => (hp_facet d j).1
  have hcover_pt : ∀ x ∈ bd d, ∃ (U : Set (V d)) (m : ℕ) (C : Fin m → Set (V d))
      (F : Fin m → V d →ᵃ[ℝ] V d), IsOpen U ∧ x ∈ U ∧
      (∀ i, HP (C i) ∧ C i ⊆ bd d ∧ EqOn b (F i) (C i)) ∧ U ∩ bd d ⊆ ⋃ i, C i := by
    intro x hx
    obtain ⟨m, C, F, hC, hmem⟩ := hb x hx
    obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp hmem
    exact ⟨U, m, C, F, hUopen, hxU, hC, hUsub⟩
  classical
  choose U m C F hUopen hxU hCF hUsub using hcover_pt
  let U' : V d → Set (V d) := fun x => if hx : x ∈ bd d then U x hx else ∅
  obtain ⟨t, htbd, htfin, htcover⟩ := hbd_comp.elim_finite_subcover_image
    (c := U') (fun x hx => by dsimp only [U']; rw [dif_pos hx]; exact hUopen x hx)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, by dsimp only [U']; rw [dif_pos hx]; exact hxU x hx⟩)
  have : Finite {x // x ∈ t} := htfin.to_subtype
  let idx := Σ x : {x // x ∈ t}, Fin (m x.1 (htbd x.2))
  have : Finite idx := Finite.instSigma
  obtain ⟨M, ⟨eIdx⟩⟩ := Finite.exists_equiv_fin idx
  let Cg : Fin M → Set (V d) := fun q => C (eIdx.symm q).1.1 (htbd (eIdx.symm q).1.2) (eIdx.symm q).2
  let Fg : Fin M → V d →ᵃ[ℝ] V d := fun q => F (eIdx.symm q).1.1 (htbd (eIdx.symm q).1.2) (eIdx.symm q).2
  have hCg_hp : ∀ q, HP (Cg q) := fun q => (hCF _ _ _).1
  have hCg_eq : ∀ q, EqOn b (Fg q) (Cg q) := fun q => (hCF _ _ _).2.2
  have hbd_sub : bd d ⊆ ⋃ q, Cg q := by
    intro x hx
    obtain ⟨x₀, hx₀t, hxU₀⟩ := mem_iUnion₂.mp (htcover hx)
    have hxU₀' : x ∈ U x₀ (htbd hx₀t) := by
      dsimp only [U'] at hxU₀
      rwa [dif_pos (htbd hx₀t)] at hxU₀
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUsub x₀ (htbd hx₀t) ⟨hxU₀', hx⟩)
    refine mem_iUnion.mpr ⟨eIdx ⟨⟨x₀, hx₀t⟩, i⟩, ?_⟩
    dsimp only [Cg]
    rw [Equiv.symm_apply_apply]
    exact hi
  -- Build cone H-polytope and affine map for each (q, j) : Fin M × Fin (d + 1)
  let Cqj (q : Fin M) (j : Fin (d + 1)) : Set (V d) := Cg q ∩ facet d j
  have hCqj_hp : ∀ q j, HP (Cqj q j) := fun q j => hp_inter (hCg_hp q) (hp_facet d j)
  let coneF (q : Fin M) (j : Fin (d + 1)) : V d →ᵃ[ℝ] V d :=
    let lam : V d →ₗ[ℝ] ℝ := (d + 1 : ℝ) • LinearMap.proj j
    let base : V d →ₗ[ℝ] V d := lam.smulRight (bary d)
    let rem : V d →ₗ[ℝ] V d := LinearMap.id - base
    let lin : V d →ₗ[ℝ] V d := base + (Fg q).linear.comp rem - lam.smulRight (Fg q 0)
    { toFun := fun y => lin y + Fg q 0
      linear := lin
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, map_add]
        abel }
  have hcone_piece : ∀ q j, ∃ K : Set (V d), HP K ∧ K ⊆ Δ d ∧
      EqOn (radialCone d b) (coneF q j) K ∧
      ∀ y ∈ sector d j, (y = bary d ∨ radProj y ∈ Cqj q j) → y ∈ K := by
    intro q j
    obtain ⟨_, k, l, c, hCeq⟩ := hCqj_hp q j
    obtain ⟨hScomp, ks, ls, cs, hSeq⟩ := hp_sector d j
    let lam : V d →ₗ[ℝ] ℝ := (d + 1 : ℝ) • LinearMap.proj j
    let rem : V d →ₗ[ℝ] V d := LinearMap.id - lam.smulRight (bary d)
    let l' : Fin k → V d →ₗ[ℝ] ℝ := fun r => (l r).comp rem + c r • lam
    let K : Set (V d) := sector d j ∩ {y : V d | ∀ r : Fin k, l' r y ≤ c r}
    have hKcl : IsClosed {y : V d | ∀ r : Fin k, l' r y ≤ c r} := by
      have heq : {y : V d | ∀ r : Fin k, l' r y ≤ c r} =
          ⋂ r : Fin k, {y : V d | l' r y ≤ c r} := by ext y; simp
      rw [heq]
      exact isClosed_iInter fun r => isClosed_le (l' r).continuous_of_finiteDimensional continuous_const
    have hKhp : HP K := by
      refine ⟨hScomp.inter_right hKcl, ks + k,
        fun i => Sum.elim ls l' (finSumFinEquiv.symm i),
        fun i => Sum.elim cs c (finSumFinEquiv.symm i), ?_⟩
      change sector d j ∩ {y | ∀ r, l' r y ≤ c r} = _
      rw [hSeq]
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        cases hi : finSumFinEquiv.symm i with
        | inl i₁ => simpa [hi] using h1 i₁
        | inr i₂ => simpa [hi] using h2 i₂
      · intro h
        exact ⟨fun i₁ => by simpa using h (finSumFinEquiv (Sum.inl i₁)),
          fun i₂ => by simpa using h (finSumFinEquiv (Sum.inr i₂))⟩
    refine ⟨K, hKhp, inter_subset_left.trans (fun _ hy => hy.1), ?_, ?_⟩
    · intro y hy
      have hys : y ∈ sector d j := hy.1
      have hμ : minCoord y = y j := minCoord_eq_of_sector hys
      have hlam : lam y = (d + 1 : ℝ) * minCoord y := by simp [lam, hμ]
      have hrem : rem y = y - ((d + 1 : ℝ) * minCoord y) • bary d := by
        simp [rem, hlam]
      have hcone_eval : coneF q j y =
          ((d + 1 : ℝ) * minCoord y) • bary d + (Fg q).linear (rem y) +
            (1 - (d + 1 : ℝ) * minCoord y) • Fg q 0 := by
        change (((lam.smulRight (bary d) y + (Fg q).linear (rem y)) - lam.smulRight (Fg q 0) y) +
          Fg q 0) = _
        simp only [LinearMap.smulRight_apply, hlam, sub_smul, one_smul]
        abel
      by_cases hne : y = bary d
      · subst hne
        rw [radialCone_bary, hcone_eval]
        have ht0 : radParam (bary d) = 0 := (radParam_eq_zero_iff (bary_mem_Δ d)).mpr rfl
        have h1 : (d + 1 : ℝ) * minCoord (bary d) = 1 := by simp [radParam] at ht0; linarith
        rw [hrem, h1, one_smul, sub_self, map_zero, sub_self, zero_smul, add_zero, add_zero]
      · have htpos : 0 < radParam y := radParam_pos_of_ne_bary hys.1 hne
        have hπmem : radProj y ∈ Cqj q j := by
          rw [hCeq]
          intro r
          have hr := hy.2 r
          simp only [l', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            smul_eq_mul, hlam] at hr
          have hrem_eq : rem y = radParam y • radProj y := by
            rw [hrem, radProj, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
          rw [hrem_eq, map_smul, smul_eq_mul] at hr
          have hmul : radParam y * l r (radProj y) ≤ radParam y * c r := by
            simp only [radParam] at hr ⊢
            linarith
          exact le_of_mul_le_mul_left hmul htpos
        rw [radialCone_of_ne d b hne, hcone_eval, hCg_eq q hπmem.1]
        have hrem_eq : rem y = radParam y • radProj y := by
          rw [hrem, radProj, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
        have hFg : Fg q (radProj y) = (Fg q).linear (radProj y) + Fg q 0 := by
          simpa [vadd_eq_add] using (Fg q).map_vadd 0 (radProj y)
        rw [hrem_eq, map_smul, hFg, smul_add]
        simp only [radParam]
        abel
    · intro y hys hdisj
      refine ⟨hys, fun r => ?_⟩
      have hμ : minCoord y = y j := minCoord_eq_of_sector hys
      have hlam : lam y = (d + 1 : ℝ) * minCoord y := by simp [lam, hμ]
      have hrem : rem y = y - ((d + 1 : ℝ) * minCoord y) • bary d := by simp [rem, hlam]
      simp only [l', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        smul_eq_mul, hlam]
      rcases hdisj with rfl | hπ
      · have ht0 : radParam (bary d) = 0 := (radParam_eq_zero_iff (bary_mem_Δ d)).mpr rfl
        have h1 : (d + 1 : ℝ) * minCoord (bary d) = 1 := by simp [radParam] at ht0; linarith
        rw [hrem, h1, one_smul, sub_self, map_zero, zero_add, mul_one]
      · rw [hCeq] at hπ
        by_cases hne : y = bary d
        · subst hne
          have ht0 : radParam (bary d) = 0 := (radParam_eq_zero_iff (bary_mem_Δ d)).mpr rfl
          have h1 : (d + 1 : ℝ) * minCoord (bary d) = 1 := by simp [radParam] at ht0; linarith
          rw [hrem, h1, one_smul, sub_self, map_zero, zero_add, mul_one]
        · have htpos : 0 < radParam y := radParam_pos_of_ne_bary hys.1 hne
          have hrem_eq : rem y = radParam y • radProj y := by
            rw [hrem, radProj, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
          rw [hrem_eq, map_smul, smul_eq_mul]
          have hmul : radParam y * l r (radProj y) ≤ radParam y * c r :=
            mul_le_mul_of_nonneg_left (hπ r) htpos.le
          simp only [radParam] at hmul ⊢
          linarith
  choose K hKhp hKsub hKeq hKmem using hcone_piece
  let ePair : Fin (M * (d + 1)) ≃ Fin M × Fin (d + 1) := finProdFinEquiv.symm
  intro y hy
  refine ⟨M * (d + 1), fun p => K (ePair p).1 (ePair p).2, fun p => coneF (ePair p).1 (ePair p).2,
    fun p => ⟨hKhp _ _, hKsub _ _, hKeq _ _⟩, ?_⟩
  have hfull : Δ d ⊆ ⋃ p, K (ePair p).1 (ePair p).2 := by
    intro z hz
    obtain ⟨j, hj⟩ := exists_minCoord_eq z
    have hzs : z ∈ sector d j := ⟨hz, fun i => hj.symm ▸ minCoord_le z i⟩
    by_cases hne : z = bary d
    · have hMne : Nonempty (Fin M) := by
        have h0 : Pi.single (0 : Fin (d + 1)) (1 : ℝ) ∈ Δ d := single_mem_stdSimplex ℝ 0
        have h1ne : (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          simp at this
        have hbd0 : Pi.single (0 : Fin (d + 1)) (1 : ℝ) ∈ bd d :=
          ⟨h0, ⟨⟨1, by omega⟩, Pi.single_eq_of_ne h1ne 1⟩⟩
        obtain ⟨q, _⟩ := mem_iUnion.mp (hbd_sub hbd0)
        exact ⟨q⟩
      obtain ⟨q⟩ := hMne
      exact mem_iUnion.mpr ⟨ePair.symm (q, j), by simpa [ePair] using hKmem q j z hzs (Or.inl hne)⟩
    · have hπbd : radProj z ∈ bd d := radProj_mem_bd hz hne
      obtain ⟨q, hq⟩ := mem_iUnion.mp (hbd_sub hπbd)
      have hπf : radProj z ∈ facet d j := radProj_mem_facet hzs hne
      exact mem_iUnion.mpr ⟨ePair.symm (q, j),
        by simpa [ePair] using hKmem q j z hzs (Or.inr ⟨hq, hπf⟩)⟩
  exact Filter.mem_of_superset self_mem_nhdsWithin hfull

end RadialConeExtension

section SkeletonInduction

private lemma continuousOn_inv_of_compact {M : Type} [TopologicalSpace M] [T2Space M]
    {d : ℕ} {α : V d → M} {α' : M → V d} (hαc : ContinuousOn α (Δ d))
    (hleft : LeftInvOn α' α (Δ d)) : ContinuousOn α' (α '' Δ d) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hcomp : IsCompact (α '' (C ∩ Δ d)) :=
    ((isCompact_stdSimplex ℝ (Fin (d + 1))).inter_left hC).image_of_continuousOn
      (hαc.mono inter_subset_right)
  refine ⟨α '' (C ∩ Δ d), hcomp.isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hyC, x, hxΔ, rfl⟩
    have hxC : x ∈ C := by rwa [hleft hxΔ] at hyC
    exact ⟨⟨x, ⟨hxC, hxΔ⟩, rfl⟩, ⟨x, hxΔ, rfl⟩⟩
  · rintro ⟨⟨x, ⟨hxC, hxΔ⟩, rfl⟩, -⟩
    exact ⟨by rwa [hleft hxΔ], ⟨x, hxΔ, rfl⟩⟩

private lemma isClosed_inter_preimage_of_continuousOn {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set X} {Z : Set Y} {f : X → Y}
    (hK : IsClosed K) (hZ : IsClosed Z) (hf : ContinuousOn f K) :
    IsClosed (K ∩ f ⁻¹' Z) := by
  obtain ⟨U, hU, hEq⟩ := (continuousOn_iff_isClosed.mp hf) Z hZ
  rw [inter_comm, hEq, inter_comm]
  exact hK.inter hU

private lemma skeleton_assembly_step
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
    (a₁ : ChartedSpace E3 M₁) (a₂ : ChartedSpace E3 M₂)
    (Λ : Type) (dim : Λ → ℕ) (face : Λ → Set Λ)
    (α : (l : Λ) → V (dim l) → M₁) (α' : (l : Λ) → M₁ → V (dim l))
    (β : (l : Λ) → V (dim l) → M₂) (β' : (l : Λ) → M₂ → V (dim l))
    (y₀ : M₂)
    (hαc : ∀ l, ContinuousOn (α l) (Δ (dim l)))
    (hαpa : ∀ l, ∀ x ∈ Δ (dim l), PA (a₁.chartAt (α l x) ∘ α l) (Δ (dim l)) x)
    (hαinv : ∀ l, LeftInvOn (α' l) (α l) (Δ (dim l)))
    (hα'pa : ∀ l, ∀ y ∈ α l '' Δ (dim l),
      PA (α' l ∘ (a₁.chartAt y).symm) ((a₁.chartAt y).symm ⁻¹' (α l '' Δ (dim l))) (a₁.chartAt y y))
    (hβc : ∀ l, ContinuousOn (β l) (Δ (dim l)))
    (hβpa : ∀ l, ∀ x ∈ Δ (dim l), PA (a₂.chartAt (β l x) ∘ β l) (Δ (dim l)) x)
    (hβinv : ∀ l, LeftInvOn (β' l) (β l) (Δ (dim l)))
    (hβ'pa : ∀ l, ∀ y ∈ β l '' Δ (dim l),
      PA (β' l ∘ (a₂.chartAt y).symm) ((a₂.chartAt y).symm ⁻¹' (β l '' Δ (dim l))) (a₂.chartAt y y))
    (hsbd : ∀ l, α l '' bd (dim l) = ⋃ m ∈ face l \ {l}, α m '' Δ (dim m))
    (htbd : ∀ l, β l '' bd (dim l) = ⋃ m ∈ face l \ {l}, β m '' Δ (dim m))
    (hface : ∀ l m, m ∈ face l → m = l ∨ dim m < dim l)
    (hsint : ∀ l m, (α l '' Δ (dim l)) ∩ (α m '' Δ (dim m)) =
      ⋃ k ∈ face l ∩ face m, α k '' Δ (dim k))
    (htint : ∀ l m, (β l '' Δ (dim l)) ∩ (β m '' Δ (dim m)) =
      ⋃ k ∈ face l ∩ face m, β k '' Δ (dim k))
    (hLF : ∀ x : M₁, ∃ W ∈ 𝓝 x, {l | (α l '' Δ (dim l) ∩ W).Nonempty}.Finite)
    (k : ℕ)
    (g : M₁ → M₂)
    (hgc : ContinuousOn g (⋃ (l : Λ) (_ : dim l < k), α l '' Δ (dim l)))
    (hginj : InjOn g (⋃ (l : Λ) (_ : dim l < k), α l '' Δ (dim l)))
    (hgim : ∀ l, dim l < k → g '' (α l '' Δ (dim l)) = β l '' Δ (dim l))
    (hgpa : ∀ x ∈ (⋃ (l : Λ) (_ : dim l < k), α l '' Δ (dim l)),
      PA (a₂.chartAt (g x) ∘ g ∘ (a₁.chartAt x).symm)
        ((a₁.chartAt x).symm ⁻¹' (⋃ (l : Λ) (_ : dim l < k), α l '' Δ (dim l)))
        (a₁.chartAt x x)) :
    ∃ g' : M₁ → M₂,
      ContinuousOn g' (⋃ (l : Λ) (_ : dim l < k + 1), α l '' Δ (dim l)) ∧
      InjOn g' (⋃ (l : Λ) (_ : dim l < k + 1), α l '' Δ (dim l)) ∧
      (∀ l, dim l < k + 1 → g' '' (α l '' Δ (dim l)) = β l '' Δ (dim l)) ∧
      ∀ x ∈ (⋃ (l : Λ) (_ : dim l < k + 1), α l '' Δ (dim l)),
        PA (a₂.chartAt (g' x) ∘ g' ∘ (a₁.chartAt x).symm)
          ((a₁.chartAt x).symm ⁻¹' (⋃ (l : Λ) (_ : dim l < k + 1), α l '' Δ (dim l)))
          (a₁.chartAt x x) := by
  classical
  let S (l : Λ) : Set M₁ := α l '' Δ (dim l)
  let T (l : Λ) : Set M₂ := β l '' Δ (dim l)
  let Sk (n : ℕ) : Set M₁ := ⋃ (l : Λ) (_ : dim l < n), S l
  have hSclosed : ∀ l, IsClosed (S l) := fun l =>
    ((isCompact_stdSimplex ℝ (Fin (dim l + 1))).image_of_continuousOn (hαc l)).isClosed
  have hSk_closed : IsClosed (Sk k) := by
    have heq : Sk k = ⋃ l : {l : Λ // dim l < k}, S l.1 := by
      ext x
      simp [Sk]
    rw [heq]
    have hlf : LocallyFinite (fun l : {l : Λ // dim l < k} => S l.1) := by
      intro x
      obtain ⟨W, hW, hfin⟩ := hLF x
      refine ⟨W, hW, ?_⟩
      exact hfin.preimage (f := Subtype.val) Subtype.val_injective.injOn
    exact hlf.isClosed_iUnion fun l => hSclosed l.1
  have hface_subS : ∀ l m, m ∈ face l → S m ⊆ S l := by
    intro l m hm
    rcases eq_or_ne m l with rfl | hne
    · exact Subset.rfl
    · have hsub : S m ⊆ ⋃ r ∈ face l \ {l}, S r := subset_biUnion_of_mem ⟨hm, hne⟩
      rw [← hsbd l] at hsub
      exact hsub.trans (image_mono fun _ hx => hx.1)
  have hface_dim_le : ∀ l m, m ∈ face l → dim m ≤ dim l := by
    intro l m hm
    rcases hface l m hm with rfl | hlt
    · exact le_rfl
    · exact hlt.le
  -- Single-cell extension for each l with dim l = k
  have hcell_ext : ∀ l : Λ, dim l = k →
      ∃ f : M₁ → M₂, ContinuousOn f (S l) ∧ InjOn f (S l) ∧ f '' S l = T l ∧
        EqOn f g (α l '' bd (dim l)) ∧
        ∀ x ∈ S l, PA (a₂.chartAt (f x) ∘ f ∘ (a₁.chartAt x).symm)
          ((a₁.chartAt x).symm ⁻¹' S l) (a₁.chartAt x x) := by
    intro l hdl
    have hα'c : ContinuousOn (α' l) (S l) := continuousOn_inv_of_compact (hαc l) (hαinv l)
    have hβ'c : ContinuousOn (β' l) (T l) := continuousOn_inv_of_compact (hβc l) (hβinv l)
    rcases Nat.eq_zero_or_pos (dim l) with hd0 | hdpos
    · -- 0-cell case: Δ 0 is a singleton
      let p₀ : V (dim l) := fun _ => 1
      have hp₀Δ : p₀ ∈ Δ (dim l) := by
        refine ⟨fun _ => zero_le_one, ?_⟩
        have hcard : Fintype.card (Fin (dim l + 1)) = 1 := by simp [hd0]
        simp [p₀, hcard]
      have hΔ0_uniq : ∀ v ∈ Δ (dim l), v = p₀ := by
        intro v hv
        funext i
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hsum : ∑ j : Fin (dim l + 1), v j = v ⟨0, by omega⟩ := by
          have : (Finset.univ : Finset (Fin (dim l + 1))) = {⟨0, by omega⟩} := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by omega)
          rw [this, Finset.sum_singleton]
        rw [hi0, ← hsum, hv.2]
      have hS0 : S l = {α l p₀} := by
        ext x
        simp only [S, mem_image, mem_singleton_iff]
        exact ⟨fun ⟨v, hv, hvx⟩ => by rw [← hvx, hΔ0_uniq v hv], fun h => ⟨p₀, hp₀Δ, h.symm⟩⟩
      have hT0 : T l = {β l p₀} := by
        ext y
        simp only [T, mem_image, mem_singleton_iff]
        exact ⟨fun ⟨v, hv, hvy⟩ => by rw [← hvy, hΔ0_uniq v hv], fun h => ⟨p₀, hp₀Δ, h.symm⟩⟩
      let f : M₁ → M₂ := fun _ => β l p₀
      refine ⟨f, continuousOn_const, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy _
        rw [hS0] at hx hy
        exact hx.trans hy.symm
      · rw [hS0, hT0, image_singleton]
      · intro x hx
        obtain ⟨v, hv, -⟩ := hx
        obtain ⟨hvΔ, i, hi⟩ := hv
        have := hΔ0_uniq v hvΔ
        have : v i = 1 := by rw [this]
        linarith
      · intro x hx
        have hxeq : x = α l p₀ := by rwa [hS0, mem_singleton_iff] at hx
        let e₁ := a₁.chartAt x
        let e₂ := a₂.chartAt (f x)
        have hxe₁ : x ∈ e₁.source := a₁.mem_chart_source x
        refine ⟨1, fun _ => {e₁ x}, fun _ => AffineMap.const ℝ E3 (e₂ (f x)), fun _ => ?_, ?_⟩
        · refine ⟨hp_singleton (e₁ x), ?_, ?_⟩
          · intro p hp
            rw [mem_singleton_iff] at hp
            subst hp
            change e₁.symm (e₁ x) ∈ S l
            rwa [e₁.left_inv hxe₁]
          · intro p hp
            rw [mem_singleton_iff] at hp
            subst hp
            change e₂ (β l p₀) = e₂ (β l p₀)
            rfl
        · rw [iUnion_const]
          refine mem_nhdsWithin.mpr ⟨e₁.target, e₁.open_target, e₁.map_source hxe₁, ?_⟩
          rintro p ⟨hp1, hp2⟩
          have hpx : e₁.symm p = x := by
            have : e₁.symm p ∈ S l := hp2
            rw [hS0, mem_singleton_iff] at this
            exact this.trans hxeq.symm
          rw [mem_singleton_iff, ← hpx, e₁.right_inv hp1]
    · -- Higher-dimensional cell (dim l > 0): conjugate boundary & apply Alexander radial cone
      have hbd_sub_Sk : α l '' bd (dim l) ⊆ Sk k := by
        rw [hsbd l]
        refine iUnion₂_subset fun m hm => ?_
        have hmlt : dim m < k := by
          rcases hface l m hm.1 with rfl | hlt
          · exact absurd rfl hm.2
          · omega
        exact subset_iUnion₂_of_subset m hmlt Subset.rfl
      have hg_bd_eq : g '' (α l '' bd (dim l)) = β l '' bd (dim l) := by
        rw [hsbd l, htbd l, image_iUnion₂]
        refine iUnion₂_congr fun m hm => ?_
        have hmlt : dim m < k := by
          rcases hface l m hm.1 with rfl | hlt
          · exact absurd rfl hm.2
          · omega
        exact hgim m hmlt
      let b : V (dim l) → V (dim l) := β' l ∘ g ∘ α l
      have hbbij : BijOn b (bd (dim l)) (bd (dim l)) := by
        have hmaps : MapsTo b (bd (dim l)) (bd (dim l)) := by
          intro z hz
          have hmem : g (α l z) ∈ β l '' bd (dim l) :=
            hg_bd_eq ▸ mem_image_of_mem g (mem_image_of_mem (α l) hz)
          obtain ⟨w, hw, hweq⟩ := hmem
          change β' l (g (α l z)) ∈ bd (dim l)
          rw [← hweq, hβinv l hw.1]
          exact hw
        have hinj : InjOn b (bd (dim l)) := by
          intro z₁ hz₁ z₂ hz₂ hEq
          have hm1 : g (α l z₁) ∈ β l '' bd (dim l) :=
            hg_bd_eq ▸ mem_image_of_mem g (mem_image_of_mem (α l) hz₁)
          have hm2 : g (α l z₂) ∈ β l '' bd (dim l) :=
            hg_bd_eq ▸ mem_image_of_mem g (mem_image_of_mem (α l) hz₂)
          obtain ⟨w₁, hw₁, hw₁eq⟩ := hm1
          obtain ⟨w₂, hw₂, hw₂eq⟩ := hm2
          have hwEq : w₁ = w₂ := by
            have : β' l (g (α l z₁)) = β' l (g (α l z₂)) := hEq
            rw [← hw₁eq, ← hw₂eq, hβinv l hw₁.1, hβinv l hw₂.1] at this
            exact this
          have hgEq : g (α l z₁) = g (α l z₂) := by rw [← hw₁eq, ← hw₂eq, hwEq]
          have hαEq : α l z₁ = α l z₂ :=
            hginj (hbd_sub_Sk ⟨z₁, hz₁, rfl⟩) (hbd_sub_Sk ⟨z₂, hz₂, rfl⟩) hgEq
          exact (hαinv l).injOn hz₁.1 hz₂.1 hαEq
        have hsurj : SurjOn b (bd (dim l)) (bd (dim l)) := by
          intro w hw
          have hmem : β l w ∈ g '' (α l '' bd (dim l)) := hg_bd_eq.symm ▸ ⟨w, hw, rfl⟩
          obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hmem
          refine ⟨z, hz, ?_⟩
          change β' l (g (α l z)) = w
          rw [hgz, hβinv l hw.1]
        exact ⟨hmaps, hinj, hsurj⟩
      have hbc : ContinuousOn b (bd (dim l)) := by
        have h1 : ContinuousOn (α l) (bd (dim l)) := (hαc l).mono fun _ hz => hz.1
        have h2 : ContinuousOn (g ∘ α l) (bd (dim l)) :=
          hgc.comp h1 fun z hz => hbd_sub_Sk ⟨z, hz, rfl⟩
        have h3 : MapsTo (g ∘ α l) (bd (dim l)) (T l) := fun z hz => by
          have hm : g (α l z) ∈ β l '' bd (dim l) :=
            hg_bd_eq ▸ mem_image_of_mem g (mem_image_of_mem (α l) hz)
          exact image_mono (fun _ hw => hw.1) hm
        exact hβ'c.comp h2 h3
      have hbpa : ∀ z ∈ bd (dim l), PA b (bd (dim l)) z := by
        intro z hz
        let x := α l z
        let y := g x
        let e₁ := a₁.chartAt x
        let e₂ := a₂.chartAt y
        have hxSk : x ∈ Sk k := hbd_sub_Sk ⟨z, hz, rfl⟩
        have hyT : y ∈ T l := by
          have hm : y ∈ β l '' bd (dim l) := hg_bd_eq ▸ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
          exact image_mono (fun _ hw => hw.1) hm
        have hα_bd : PA (e₁ ∘ α l) (bd (dim l)) z := by
          rw [bd_eq_iUnion_facet]
          exact pa_mono_of_hp_union (hαpa l z hz.1)
            (fun j => ⟨hp_facet (dim l) j, fun _ hw => hw.1⟩)
        have hα_c : ContinuousWithinAt (α l) (bd (dim l)) z :=
          (hαc l z hz.1).mono fun _ hw => hw.1
        have h1_c : ContinuousWithinAt (e₁ ∘ α l) (bd (dim l)) z :=
          (e₁.continuousAt (a₁.mem_chart_source x)).continuousWithinAt.comp hα_c (mapsTo_univ _ _)
        have hpre1 : (α l) ⁻¹' e₁.source ∈ 𝓝[bd (dim l)] z :=
          hα_c.preimage_mem_nhdsWithin (e₁.open_source.mem_nhds (a₁.mem_chart_source x))
        have hmaps1 : ∀ᶠ w in 𝓝[bd (dim l)] z, (e₁ ∘ α l) w ∈ e₁.symm ⁻¹' Sk k := by
          filter_upwards [self_mem_nhdsWithin, hpre1] with w hw hwsrc
          change e₁.symm (e₁ (α l w)) ∈ Sk k
          rw [e₁.left_inv hwsrc]
          exact hbd_sub_Sk ⟨w, hw, rfl⟩
        have hpa1 : PA ((e₂ ∘ g ∘ e₁.symm) ∘ (e₁ ∘ α l)) (bd (dim l)) z :=
          pa_comp (hgpa x hxSk) hα_bd h1_c hmaps1
        have hpa1' : PA (e₂ ∘ g ∘ α l) (bd (dim l)) z := by
          refine pa_congr_of_nhdsWithin hpa1 ?_
          filter_upwards [hpre1] with w hwsrc
          simp only [Function.comp_apply, e₁.left_inv hwsrc]
        have hgα_c : ContinuousWithinAt (g ∘ α l) (bd (dim l)) z :=
          (hgc x hxSk).comp hα_c fun w hw => hbd_sub_Sk ⟨w, hw, rfl⟩
        have h2_c : ContinuousWithinAt (e₂ ∘ g ∘ α l) (bd (dim l)) z :=
          (e₂.continuousAt (a₂.mem_chart_source y)).continuousWithinAt.comp
            (f := g ∘ α l) hgα_c (mapsTo_univ _ _)
        have hpre2 : (g ∘ α l) ⁻¹' e₂.source ∈ 𝓝[bd (dim l)] z :=
          hgα_c.preimage_mem_nhdsWithin (e₂.open_source.mem_nhds (a₂.mem_chart_source y))
        have hmaps2 : ∀ᶠ w in 𝓝[bd (dim l)] z, (e₂ ∘ g ∘ α l) w ∈ e₂.symm ⁻¹' T l := by
          filter_upwards [self_mem_nhdsWithin, hpre2] with w hw hwsrc
          change e₂.symm (e₂ ((g ∘ α l) w)) ∈ T l
          rw [e₂.left_inv hwsrc]
          have hm : g (α l w) ∈ β l '' bd (dim l) := hg_bd_eq ▸ ⟨α l w, ⟨w, hw, rfl⟩, rfl⟩
          exact image_mono (fun _ hu => hu.1) hm
        have hpa2 : PA ((β' l ∘ e₂.symm) ∘ (e₂ ∘ g ∘ α l)) (bd (dim l)) z :=
          pa_comp (hβ'pa l y hyT) hpa1' h2_c hmaps2
        refine pa_congr_of_nhdsWithin hpa2 ?_
        filter_upwards [hpre2] with w hwsrc
        change β' l (e₂.symm (e₂ ((g ∘ α l) w))) = b w
        rw [e₂.left_inv hwsrc]
        rfl
      let B : V (dim l) → V (dim l) := radialCone (dim l) b
      have hBbij : BijOn B (Δ (dim l)) (Δ (dim l)) := radialCone_bijOn (dim l) hbbij
      have hBc : ContinuousOn B (Δ (dim l)) := radialCone_continuousOn (dim l) hbbij.mapsTo hbc
      have hBpa : ∀ z ∈ Δ (dim l), PA B (Δ (dim l)) z := radialCone_pa (dim l) hdpos hbpa
      have hBeq : EqOn B b (bd (dim l)) := radialCone_eqOn_bd (dim l) b
      let f : M₁ → M₂ := β l ∘ B ∘ α' l
      have hα'maps : MapsTo (α' l) (S l) (Δ (dim l)) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hαinv l hz]
        exact hz
      refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hβc l).comp (hBc.comp hα'c hα'maps) (fun x hx => hBbij.mapsTo (hα'maps hx))
      · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hEq
        simp only [f, Function.comp_apply, hαinv l hz₁, hαinv l hz₂] at hEq
        have hBeq' : B z₁ = B z₂ :=
          (hβinv l).injOn (hBbij.mapsTo hz₁) (hBbij.mapsTo hz₂) hEq
        rw [hBbij.injOn hz₁ hz₂ hBeq']
      · apply Subset.antisymm
        · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          simp only [f, Function.comp_apply, hαinv l hz]
          exact ⟨B z, hBbij.mapsTo hz, rfl⟩
        · rintro _ ⟨w, hw, rfl⟩
          obtain ⟨z, hz, hBz⟩ := hBbij.surjOn hw
          refine ⟨α l z, ⟨z, hz, rfl⟩, ?_⟩
          simp only [f, Function.comp_apply, hαinv l hz, hBz]
      · rintro _ ⟨z, hz, rfl⟩
        simp only [f, Function.comp_apply, hαinv l hz.1, hBeq hz]
        have hm : g (α l z) ∈ β l '' bd (dim l) := hg_bd_eq ▸ ⟨α l z, ⟨z, hz, rfl⟩, rfl⟩
        obtain ⟨w, hw, hweq⟩ := hm
        change β l (β' l (g (α l z))) = g (α l z)
        rw [← hweq, hβinv l hw.1]
      · intro x hx
        let e₁ := a₁.chartAt x
        let y := f x
        let e₂ := a₂.chartAt y
        have hxe₁ : x ∈ e₁.source := a₁.mem_chart_source x
        have hα'x : α' l x ∈ Δ (dim l) := hα'maps hx
        have hBα'x : B (α' l x) ∈ Δ (dim l) := hBbij.mapsTo hα'x
        have h1_c : ContinuousWithinAt (α' l ∘ e₁.symm) (e₁.symm ⁻¹' S l) (e₁ x) := by
          have he₁c : ContinuousWithinAt e₁.symm (e₁.symm ⁻¹' S l) (e₁ x) :=
            (e₁.symm.continuousAt (e₁.map_source hxe₁)).continuousWithinAt
          have hx' : e₁.symm (e₁ x) = x := e₁.left_inv hxe₁
          exact (hx' ▸ hα'c x hx).comp he₁c (mapsTo_preimage _ _)
        have hmaps1 : ∀ᶠ p in 𝓝[e₁.symm ⁻¹' S l] (e₁ x), (α' l ∘ e₁.symm) p ∈ Δ (dim l) := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          exact hα'maps hp
        have hpa1 : PA (B ∘ α' l ∘ e₁.symm) (e₁.symm ⁻¹' S l) (e₁ x) := by
          have hBpa' : PA B (Δ (dim l)) ((α' l ∘ e₁.symm) (e₁ x)) := by
            simpa [Function.comp_apply, e₁.left_inv hxe₁] using hBpa (α' l x) hα'x
          exact pa_comp hBpa' (hα'pa l x hx) h1_c hmaps1
        have h2_c : ContinuousWithinAt (B ∘ α' l ∘ e₁.symm) (e₁.symm ⁻¹' S l) (e₁ x) := by
          have hBc' : ContinuousWithinAt B (Δ (dim l)) ((α' l ∘ e₁.symm) (e₁ x)) := by
            simpa [Function.comp_apply, e₁.left_inv hxe₁] using hBc (α' l x) hα'x
          exact hBc'.tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_c.tendsto hmaps1)
        have hmaps2 : ∀ᶠ p in 𝓝[e₁.symm ⁻¹' S l] (e₁ x), (B ∘ α' l ∘ e₁.symm) p ∈ Δ (dim l) := by
          filter_upwards [hmaps1] with p hp
          exact hBbij.mapsTo hp
        have hβpa' : PA (e₂ ∘ β l) (Δ (dim l)) ((B ∘ α' l ∘ e₁.symm) (e₁ x)) := by
          have hval : (B ∘ α' l ∘ e₁.symm) (e₁ x) = B (α' l x) := by
            simp [Function.comp_apply, e₁.left_inv hxe₁]
          rw [hval]
          exact hβpa l (B (α' l x)) hBα'x
        exact pa_comp (f := B ∘ α' l ∘ e₁.symm) (g := e₂ ∘ β l) hβpa' hpa1 h2_c hmaps2
  choose fcell hfc hfinj hfim hfeq hfpa using hcell_ext
  -- Paste g on Sk k and fcell l on S l (dim l = k)
  let g' : M₁ → M₂ := fun x =>
    if hx : x ∈ Sk k then g x
    else if hx' : ∃ l, dim l = k ∧ x ∈ S l then fcell hx'.choose hx'.choose_spec.1 x
    else y₀
  have hg'_Sk : EqOn g' g (Sk k) := fun x hx => by simp [g', hx]
  have hg'_cell : ∀ l (hdl : dim l = k), EqOn g' (fcell l hdl) (S l) := by
    intro l hdl x hx
    by_cases hxSk : x ∈ Sk k
    · simp only [g', hxSk, ↓reduceDIte]
      obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hxSk
      have hxint : x ∈ S l ∩ S m := ⟨hx, hxm⟩
      rw [hsint l m] at hxint
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hxint
      have hrl : r ≠ l := by
        intro hEq
        subst hEq
        have := hface_dim_le m r hr.2
        omega
      have hxbd : x ∈ α l '' bd (dim l) := by
        rw [hsbd l]
        exact mem_iUnion₂.mpr ⟨r, ⟨hr.1, hrl⟩, hxr⟩
      exact (hfeq l hdl hxbd).symm
    · have hex : ∃ m, dim m = k ∧ x ∈ S m := ⟨l, hdl, hx⟩
      simp only [g', hxSk, ↓reduceDIte, hex]
      let l' := hex.choose
      have hdl' : dim l' = k := hex.choose_spec.1
      have hxl' : x ∈ S l' := hex.choose_spec.2
      by_cases heq : l' = l
      · subst heq
        rfl
      · exfalso
        have hxint : x ∈ S l' ∩ S l := ⟨hxl', hx⟩
        rw [hsint l' l] at hxint
        obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hxint
        have hrlt : dim r < k := by
          rcases hface l' r hr.1 with rfl | hlt
          · rcases hface l l' hr.2 with hll' | hlt'
            · exact absurd hll' heq
            · omega
          · omega
        exact hxSk (mem_iUnion₂.mpr ⟨r, hrlt, hxr⟩)
  have hg'_im : ∀ l, dim l < k + 1 → g' '' S l = T l := by
    intro l hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
    · have hsub : S l ⊆ Sk k := subset_iUnion₂_of_subset l hlt' Subset.rfl
      rw [image_congr (hg'_Sk.mono hsub)]
      exact hgim l hlt'
    · rw [image_congr (hg'_cell l heq)]
      exact hfim l heq
  have hg'_injOn_cell : ∀ l, dim l < k + 1 → InjOn g' (S l) := by
    intro l hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
    · have hsub : S l ⊆ Sk k := subset_iUnion₂_of_subset l hlt' Subset.rfl
      exact (hginj.mono hsub).congr (hg'_Sk.mono hsub).symm
    · exact (hfinj l heq).congr (hg'_cell l heq).symm
  have hg'_inj : InjOn g' (Sk (k + 1)) := by
    intro x hx y hy hxy
    obtain ⟨l, hdl, hxl⟩ := mem_iUnion₂.mp hx
    obtain ⟨m, hdm, hym⟩ := mem_iUnion₂.mp hy
    have hgxT : g' x ∈ T l ∩ T m :=
      ⟨hg'_im l hdl ▸ mem_image_of_mem g' hxl, hxy ▸ (hg'_im m hdm ▸ mem_image_of_mem g' hym)⟩
    rw [htint l m] at hgxT
    obtain ⟨r, hr, hgxTr⟩ := mem_iUnion₂.mp hgxT
    have hdr : dim r < k + 1 := lt_of_le_of_lt (hface_dim_le l r hr.1) hdl
    obtain ⟨z, hzr, hgz⟩ := (hg'_im r hdr).symm.subset hgxTr
    have hzl : z ∈ S l := hface_subS l r hr.1 hzr
    have hzm : z ∈ S m := hface_subS m r hr.2 hzr
    have hzx : z = x := hg'_injOn_cell l hdl hzl hxl hgz
    have hzy : z = y := hg'_injOn_cell m hdm hzm hym (hgz.trans hxy)
    exact hzx.symm.trans hzy
  have hg'_cont : ContinuousOn g' (Sk (k + 1)) := by
    intro x hx
    obtain ⟨W, hWnhds, hWfin⟩ := hLF x
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hWnhds
    let F : Set Λ := {l | (S l ∩ W).Nonempty}
    have : Finite {l : Λ // l ∈ F ∧ dim l = k} :=
      (hWfin.subset fun _ h => h.1).to_subtype
    let piece : Option {l : Λ // l ∈ F ∧ dim l = k} → Set M₁
      | none => Sk k
      | some l => S l.1
    have hpiece_closed : ∀ i, IsClosed (piece i) := by
      rintro (rfl | l)
      · exact hSk_closed
      · exact hSclosed l.1
    have hpiece_cont : ∀ i, ContinuousOn g' (piece i) := by
      rintro (rfl | l)
      · exact hgc.congr hg'_Sk
      · exact (hfc l.1 l.2.2).congr (hg'_cell l.1 l.2.2)
    have hU_sub : U ∩ Sk (k + 1) ⊆ ⋃ i, piece i := by
      rintro z ⟨hzU, hzSk⟩
      obtain ⟨l, hlt, hzl⟩ := mem_iUnion₂.mp hzSk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact mem_iUnion.mpr ⟨none, mem_iUnion₂.mpr ⟨l, hlt', hzl⟩⟩
      · have hlF : l ∈ F := ⟨z, hzl, hUsub hzU⟩
        exact mem_iUnion.mpr ⟨some ⟨l, hlF, heq⟩, hzl⟩
    have hcont_union : ContinuousOn g' (⋃ i, piece i) :=
      (locallyFinite_of_finite piece).continuousOn_iUnion hpiece_closed hpiece_cont
    have hxU_mem : x ∈ ⋃ i, piece i := hU_sub ⟨hxU, hx⟩
    have hnhds : U ∩ Sk (k + 1) ∈ 𝓝[Sk (k + 1)] x :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hxU)) self_mem_nhdsWithin
    exact ((hcont_union x hxU_mem).mono hU_sub).mono_of_mem_nhdsWithin hnhds
  have hg'_pa : ∀ x ∈ Sk (k + 1),
      PA (a₂.chartAt (g' x) ∘ g' ∘ (a₁.chartAt x).symm)
        ((a₁.chartAt x).symm ⁻¹' Sk (k + 1)) (a₁.chartAt x x) := by
    intro x hx
    let e₁ := a₁.chartAt x
    let e₂ := a₂.chartAt (g' x)
    have hxe₁ : x ∈ e₁.source := a₁.mem_chart_source x
    obtain ⟨W, hWnhds, hWfin⟩ := hLF x
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hWnhds
    let V₁ : Set E3 := e₁.target ∩ e₁.symm ⁻¹' U
    have hV₁open : IsOpen V₁ := e₁.isOpen_inter_preimage_symm hUopen
    have hxV₁ : e₁ x ∈ V₁ := ⟨e₁.map_source hxe₁, by simp [e₁.left_inv hxe₁, hxU]⟩
    obtain ⟨K₀, hK₀hp, hK₀nhds, hK₀sub⟩ := exists_hp_mem_nhds_subset (hV₁open.mem_nhds hxV₁)
    let F : Set Λ := {l | (S l ∩ W).Nonempty}
    have : Finite {l : Λ // l ∈ F ∧ dim l = k} :=
      (hWfin.subset fun _ h => h.1).to_subtype
    let Kpiece : Option {l : Λ // l ∈ F ∧ dim l = k} → Set E3
      | none => K₀ ∩ e₁.symm ⁻¹' Sk k
      | some l => K₀ ∩ e₁.symm ⁻¹' S l.1
    have he₁c : ContinuousOn e₁.symm K₀ := e₁.continuousOn_symm.mono (hK₀sub.trans inter_subset_left)
    have hKpiece_closed : ∀ i, IsClosed (Kpiece i) := by
      rintro (rfl | l)
      · exact isClosed_inter_preimage_of_continuousOn hK₀hp.1.isClosed hSk_closed he₁c
      · exact isClosed_inter_preimage_of_continuousOn hK₀hp.1.isClosed (hSclosed l.1) he₁c
    have hKpiece_pa : ∀ i, e₁ x ∈ Kpiece i → PA (e₂ ∘ g' ∘ e₁.symm) (Kpiece i) (e₁ x) := by
      rintro (rfl | l) hmem
      · have hxSk : x ∈ Sk k := by
          have : e₁.symm (e₁ x) ∈ Sk k := hmem.2
          rwa [e₁.left_inv hxe₁] at this
        have hgeq : g' x = g x := hg'_Sk hxSk
        have hpa0 : PA (e₂ ∘ g ∘ e₁.symm) (e₁.symm ⁻¹' Sk k) (e₁ x) := by
          simpa only [e₁, e₂, hgeq] using hgpa x hxSk
        have hpa1 : PA (e₂ ∘ g' ∘ e₁.symm) (e₁.symm ⁻¹' Sk k) (e₁ x) :=
          pa_congr hpa0 fun p hp => by simp [Function.comp_apply, hg'_Sk hp]
        exact pa_mono_of_mem_nhdsWithin hpa1 inter_subset_right
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hK₀nhds) self_mem_nhdsWithin)
      · have hxl : x ∈ S l.1 := by
          have : e₁.symm (e₁ x) ∈ S l.1 := hmem.2
          rwa [e₁.left_inv hxe₁] at this
        have hfeq' : g' x = fcell l.1 l.2.2 x := hg'_cell l.1 l.2.2 hxl
        have hpa0 : PA (e₂ ∘ fcell l.1 l.2.2 ∘ e₁.symm) (e₁.symm ⁻¹' S l.1) (e₁ x) := by
          simpa only [e₁, e₂, hfeq'] using hfpa l.1 l.2.2 x hxl
        have hpa1 : PA (e₂ ∘ g' ∘ e₁.symm) (e₁.symm ⁻¹' S l.1) (e₁ x) :=
          pa_congr hpa0 fun p hp => by simp [Function.comp_apply, hg'_cell l.1 l.2.2 hp]
        exact pa_mono_of_mem_nhdsWithin hpa1 inter_subset_right
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hK₀nhds) self_mem_nhdsWithin)
    have hunion_eq : (⋃ i, Kpiece i) = K₀ ∩ e₁.symm ⁻¹' Sk (k + 1) := by
      ext p
      simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨(rfl | l), hpK, hpZ⟩
        · refine ⟨hpK, ?_⟩
          obtain ⟨m, hmlt, hpm⟩ := mem_iUnion₂.mp hpZ
          exact mem_iUnion₂.mpr ⟨m, Nat.lt_succ_of_lt hmlt, hpm⟩
        · exact ⟨hpK, mem_iUnion₂.mpr ⟨l.1, by omega, hpZ⟩⟩
      · rintro ⟨hpK, hpSk⟩
        obtain ⟨m, hmlt, hpm⟩ := mem_iUnion₂.mp hpSk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmlt with hlt' | heq
        · exact ⟨none, hpK, mem_iUnion₂.mpr ⟨m, hlt', hpm⟩⟩
        · have hmF : m ∈ F := ⟨e₁.symm p, hpm, hUsub (hK₀sub hpK).2⟩
          exact ⟨some ⟨m, hmF, heq⟩, hpK, hpm⟩
    have hpa_inter : PA (e₂ ∘ g' ∘ e₁.symm) (K₀ ∩ e₁.symm ⁻¹' Sk (k + 1)) (e₁ x) := by
      rw [← hunion_eq]
      exact pa_of_finite_closed_union hKpiece_closed hKpiece_pa
    exact pa_of_subset_of_mem_nhdsWithin hpa_inter inter_subset_right
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hK₀nhds) self_mem_nhdsWithin)
  exact ⟨g', hg'_cont, hg'_inj, hg'_im, hg'_pa⟩

end SkeletonInduction

end CellDiagramAssembly

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro M₁ M₂ _ _ _ _ a₁ a₂ Λ dim face α β S T hcell hpair hLF hcov
  dsimp only [S, T] at hcell hpair hLF hcov ⊢
  rcases isEmpty_or_nonempty M₁ with hE | hM
  · refine ⟨isEmptyElim, continuous_of_discreteTopology, fun x => hE.elim x,
      fun x => hE.elim x, fun l => hE.elim (α l 0)⟩
  · obtain ⟨x₀⟩ := hM
    have hcov_x₀ : x₀ ∈ ⋃ l, α l '' Δ (dim l) := by
      change x₀ ∈ ⋃ l, α l '' stdSimplex ℝ (Fin (dim l + 1))
      rw [hcov]
      exact mem_univ x₀
    obtain ⟨l₀, _⟩ := mem_iUnion.mp hcov_x₀
    let y₀ : M₂ := β l₀ 0
    choose α' hαinv hα'pa using fun l => (hcell l).2.1.2.2
    choose β' hβinv hβ'pa using fun l => (hcell l).2.2.1.2.2
    have hbase : ∃ g : M₁ → M₂,
        ContinuousOn g (⋃ (l : Λ) (_ : dim l < 0), α l '' Δ (dim l)) ∧
        InjOn g (⋃ (l : Λ) (_ : dim l < 0), α l '' Δ (dim l)) ∧
        (∀ l, dim l < 0 → g '' (α l '' Δ (dim l)) = β l '' Δ (dim l)) ∧
        ∀ x ∈ (⋃ (l : Λ) (_ : dim l < 0), α l '' Δ (dim l)),
          PA (a₂.chartAt (g x) ∘ g ∘ (a₁.chartAt x).symm)
            ((a₁.chartAt x).symm ⁻¹' (⋃ (l : Λ) (_ : dim l < 0), α l '' Δ (dim l)))
            (a₁.chartAt x x) := by
      refine ⟨fun _ => y₀, continuousOn_const, ?_, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
    have hind : ∀ n : ℕ, ∃ g : M₁ → M₂,
        ContinuousOn g (⋃ (l : Λ) (_ : dim l < n), α l '' Δ (dim l)) ∧
        InjOn g (⋃ (l : Λ) (_ : dim l < n), α l '' Δ (dim l)) ∧
        (∀ l, dim l < n → g '' (α l '' Δ (dim l)) = β l '' Δ (dim l)) ∧
        ∀ x ∈ (⋃ (l : Λ) (_ : dim l < n), α l '' Δ (dim l)),
          PA (a₂.chartAt (g x) ∘ g ∘ (a₁.chartAt x).symm)
            ((a₁.chartAt x).symm ⁻¹' (⋃ (l : Λ) (_ : dim l < n), α l '' Δ (dim l)))
            (a₁.chartAt x x) := by
      intro n
      induction n with
      | zero => exact hbase
      | succ k ih =>
        obtain ⟨g, hgc, hginj, hgim, hgpa⟩ := ih
        exact skeleton_assembly_step a₁ a₂ Λ dim face α α' β β' y₀
          (fun l => (hcell l).2.1.1) (fun l => (hcell l).2.1.2.1) hαinv hα'pa
          (fun l => (hcell l).2.2.1.1) (fun l => (hcell l).2.2.1.2.1) hβinv hβ'pa
          (fun l => (hcell l).2.2.2.1) (fun l => (hcell l).2.2.2.2)
          (fun l m => (hpair l m).1) (fun l m => (hpair l m).2.1) (fun l m => (hpair l m).2.2)
          hLF k g hgc hginj hgim hgpa
    obtain ⟨f, hfc, hfinj, hfim, hfpa⟩ := hind 4
    have hSk4 : (⋃ (l : Λ) (_ : dim l < 4), α l '' Δ (dim l)) = univ := by
      rw [← hcov]
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨l, _, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨l, by have := (hcell l).1; omega, hl⟩⟩
    rw [hSk4] at hfc hfinj hfpa
    refine ⟨f, continuousOn_univ.mp hfc, Set.injOn_univ.mp hfinj,
      fun x => hfpa x (mem_univ x),
      fun l => hfim l (by have := (hcell l).1; omega)⟩

