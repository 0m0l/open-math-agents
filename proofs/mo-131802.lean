import OMAStatements.S_mo_131802
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension


open Set Filter Topology MeasureTheory
open scoped ContDiff Topology

namespace MO131802

/-- A countable family of open-domain maps from a lower dimensional Euclidean
model cannot forbid every perturbation direction in the output space. -/
theorem exists_avoiding_images {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {ι : Type*} [Countable ι] (s : ι → Set D) (f : ι → D → V)
    (hf : ∀ i x, x ∈ s i → ContDiffAt ℝ 1 (f i) x)
    (hd : Module.finrank ℝ D < Module.finrank ℝ V) :
    ∃ v : V, ∀ i, v ∉ f i '' s i := by
  have hdim (i : ι) : dimH (f i '' s i) ≤ Module.finrank ℝ D := by
    refine (dimH_image_le_of_locally_lipschitzOn ?_).trans ?_
    · intro x hx
      obtain ⟨K, t, ht, hLip⟩ :=
        (hf i x hx).exists_lipschitzOnWith
      exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩
    · exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank D)
  have hbad : dimH (⋃ i, f i '' s i) < Module.finrank ℝ V := by
    rw [dimH_iUnion]
    exact (iSup_le hdim).trans_lt (Nat.cast_lt.2 hd)
  obtain ⟨v, hv⟩ := (dense_compl_of_dimH_lt_finrank hbad).nonempty
  exact ⟨v, fun i h => hv (mem_iUnion.2 ⟨i, h⟩)⟩

/-- If the coefficient avoids the one bad vector for each nonzero new difference,
a smooth-bump update preserves past distinctions and enforces new distinctions. -/
theorem nonzero_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v c : V) (a : ℝ) (hc : a ≠ 0 → c ≠ -(a⁻¹ • v))
    (h : v ≠ 0 ∨ a ≠ 0) : v + a • c ≠ 0 := by
  intro heq
  by_cases ha : a = 0
  · subst a
    simp at heq
    exact h.elim (fun h' => h' heq) (fun h' => h' rfl)
  · apply hc ha
    have e : a • c = -v := eq_neg_of_add_eq_zero_right heq
    have e' := congrArg (fun w : V => a⁻¹ • w) e
    simpa [smul_smul, ha] using e'



/-- One coefficient updates a chartwise smooth map, preserving all previously nonzero
differences and tangent values, and detects every new nonzero bump difference or tangent. -/
theorem avoiding_coefficient {D V X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Countable ι]
    (U : ι → Set D) (ψ : ι → D → X) (cover : ∀ x, ∃ i p, p ∈ U i ∧ ψ i p = x)
    (g : X → V) (φ : X → ℝ)
    (hg : ∀ i p, p ∈ U i → ContDiffAt ℝ ∞ (g ∘ ψ i) p)
    (hφ : ∀ i p, p ∈ U i → ContDiffAt ℝ ∞ (φ ∘ ψ i) p)
    (hD : Module.finrank ℝ (D × D) < Module.finrank ℝ V) :
    ∃ c : V,
      let G : X → V := fun x => g x + φ x • c
      (∀ (x y : X), g x ≠ g y ∨ φ x ≠ φ y → G x ≠ G y) ∧
      ∀ (i : ι) (p v : D), p ∈ U i →
        (fderiv ℝ (g ∘ ψ i) p v ≠ 0 ∨ fderiv ℝ (φ ∘ ψ i) p v ≠ 0) →
        fderiv ℝ (G ∘ ψ i) p v ≠ 0 := by
  let sP : ι × ι → Set (D × D) := fun i =>
    {p | p.1 ∈ U i.1 ∧ p.2 ∈ U i.2 ∧ φ (ψ i.1 p.1) - φ (ψ i.2 p.2) ≠ 0}
  let fP : ι × ι → D × D → V := fun i p =>
    -((φ (ψ i.1 p.1) - φ (ψ i.2 p.2))⁻¹ • (g (ψ i.1 p.1) - g (ψ i.2 p.2)))
  let sT : ι → Set (D × D) := fun i =>
    {p | p.1 ∈ U i ∧ fderiv ℝ (φ ∘ ψ i) p.1 p.2 ≠ 0}
  let fT : ι → D × D → V := fun i p =>
    -((fderiv ℝ (φ ∘ ψ i) p.1 p.2)⁻¹ • fderiv ℝ (g ∘ ψ i) p.1 p.2)
  let s : (ι × ι) ⊕ ι → Set (D × D) := Sum.elim sP sT
  let f : (ι × ι) ⊕ ι → D × D → V := Sum.elim fP fT
  have h1 : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h2 : (1 : ℕ∞ω) + 1 ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hsm (i) (p : D × D) (hp : p ∈ s i) : ContDiffAt ℝ 1 (f i) p := by
    cases i with
    | inl i =>
      change p.1 ∈ U i.1 ∧ p.2 ∈ U i.2 ∧ _ at hp
      rcases hp with ⟨h₁, h₂, hn⟩
      exact ((((((hφ i.1 p.1 h₁).comp p contDiffAt_fst).sub
          ((hφ i.2 p.2 h₂).comp p contDiffAt_snd)).inv hn).smul
        (((hg i.1 p.1 h₁).comp p contDiffAt_fst).sub
          ((hg i.2 p.2 h₂).comp p contDiffAt_snd))).neg.of_le h1)
    | inr i =>
      change p.1 ∈ U i ∧ _ at hp
      rcases hp with ⟨h₁, hn⟩
      have hdg : ContDiffAt ℝ 1 (fun q : D × D => fderiv ℝ (g ∘ ψ i) q.1 q.2) p :=
        (((hg i p.1 h₁).fderiv_right h2).comp p
          contDiffAt_fst).clm_apply contDiffAt_snd
      have hdφ : ContDiffAt ℝ 1 (fun q : D × D => fderiv ℝ (φ ∘ ψ i) q.1 q.2) p :=
        (((hφ i p.1 h₁).fderiv_right h2).comp p
          contDiffAt_fst).clm_apply contDiffAt_snd
      exact ((hdφ.inv hn).smul hdg).neg
  obtain ⟨c, hc⟩ := exists_avoiding_images s f hsm hD
  refine ⟨c, ?_, ?_⟩
  · intro x y hxy heq
    obtain ⟨i, p, hp, rfl⟩ := cover x
    obtain ⟨j, q, hq, rfl⟩ := cover y
    have hne : g (ψ i p) - g (ψ j q) ≠ 0 ∨ φ (ψ i p) - φ (ψ j q) ≠ 0 := by
      simpa only [sub_ne_zero] using hxy
    have havo : φ (ψ i p) - φ (ψ j q) ≠ 0 →
        c ≠ -((φ (ψ i p) - φ (ψ j q))⁻¹ • (g (ψ i p) - g (ψ j q))) := by
      intro ha e
      exact hc (Sum.inl (i, j)) ⟨(p,q), ⟨hp,hq,ha⟩, e.symm⟩
    apply nonzero_add_smul _ _ _ havo hne
    rw [sub_smul, sub_add_sub_comm, sub_eq_zero]
    exact heq
  · intro i p v hp hv
    change fderiv ℝ (fun z => (g ∘ ψ i) z + (φ ∘ ψ i) z • c) p v ≠ 0
    rw [fderiv_fun_add ((hg i p hp).differentiableAt (by simp))
      (((hφ i p hp).smul_const c).differentiableAt (by simp)), fderiv_smul_const ((hφ i p hp).differentiableAt (by simp))]
    change fderiv ℝ (g ∘ ψ i) p v + fderiv ℝ (φ ∘ ψ i) p v • c ≠ 0
    exact nonzero_add_smul _ _ _ (fun hn e => hc (Sum.inr i) ⟨(p,v), ⟨hp,hn⟩, e.symm⟩) hv



/-- Locally, all but finitely many terms vanish simultaneously. -/
theorem eventually_zero_tail {X : Type*} [TopologicalSpace X] (φ : ℕ → X → ℝ)
    (hlf : LocallyFinite (fun j => Function.support (φ j))) (x : X) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j ≥ N, φ j y = 0 := by
  obtain ⟨t, ht, htfin⟩ := hlf x
  obtain ⟨N, hN⟩ := htfin.bddAbove
  refine ⟨N + 1, Filter.mem_of_superset ht ?_⟩
  intro y hy j hj
  by_contra hn
  exact (not_lt_of_ge (hN ⟨y, hn, hy⟩)) (Nat.lt_of_succ_le hj)

/-- Countably many locally finite smooth scalar probes can be combined into
one Euclidean-valued smooth injection, with tangent detection in every given chart,
provided the target dimension is more than twice the chart dimension. -/
theorem embed_from_probes {D V X : Type*} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Countable ι]
    (U : ι → Set D) (ψ : ι → D → X) (cover : ∀ x, ∃ i p, p ∈ U i ∧ ψ i p = x)
    (hψ : ∀ i p, p ∈ U i → ContinuousAt (ψ i) p)
    (φ : ℕ → X → ℝ) (hφ : ∀ j i p, p ∈ U i → ContDiffAt ℝ ∞ (φ j ∘ ψ i) p)
    (hlf : LocallyFinite (fun j => Function.support (φ j)))
    (hsep : ∀ x y, x ≠ y → ∃ j, φ j x ≠ φ j y)
    (htan : ∀ i p v, p ∈ U i → v ≠ 0 → ∃ j, fderiv ℝ (φ j ∘ ψ i) p v ≠ 0)
    (hD : Module.finrank ℝ (D × D) < Module.finrank ℝ V) :
    ∃ g : X → V, Function.Injective g ∧
      (∀ i p, p ∈ U i → ContDiffAt ℝ ∞ (g ∘ ψ i) p) ∧
      ∀ i p, p ∈ U i → Function.Injective (fderiv ℝ (g ∘ ψ i) p) := by
  classical
  let S := {g : X → V // ∀ i p, p ∈ U i → ContDiffAt ℝ ∞ (g ∘ ψ i) p}
  let c (j : ℕ) (g : S) := (avoiding_coefficient U ψ cover g.1 (φ j) g.2 (hφ j) hD).choose
  let step (j : ℕ) (g : S) : S :=
    ⟨fun x => g.1 x + φ j x • c j g, fun i p hp => (g.2 i p hp).add ((hφ j i p hp).smul_const _)⟩
  let pref : ℕ → S := Nat.rec ⟨fun _ => 0, fun i p hp => contDiffAt_const⟩ step
  have hs (j : ℕ) (x : X) :
      (pref (j + 1)).1 x = (pref j).1 x + φ j x • c j (pref j) := rfl
  have hsP (j : ℕ) (x y : X)
      (h : (pref j).1 x ≠ (pref j).1 y ∨ φ j x ≠ φ j y) :
      (pref (j+1)).1 x ≠ (pref (j+1)).1 y :=
    (avoiding_coefficient U ψ cover (pref j).1 (φ j) (pref j).2 (hφ j) hD).choose_spec.1 x y h
  have hsT (j : ℕ) (i : ι) (p v : D) (hp : p ∈ U i)
      (h : fderiv ℝ ((pref j).1 ∘ ψ i) p v ≠ 0 ∨ fderiv ℝ (φ j ∘ ψ i) p v ≠ 0) :
      fderiv ℝ ((pref (j+1)).1 ∘ ψ i) p v ≠ 0 :=
    (avoiding_coefficient U ψ cover (pref j).1 (φ j) (pref j).2 (hφ j) hD).choose_spec.2 i p v hp h
  have hstable (x : X) (N k : ℕ) (hNk : N ≤ k) (hz : ∀ j ≥ N, φ j x = 0) :
      (pref k).1 x = (pref N).1 x := by
    induction k, hNk using Nat.le_induction with
    | base => rfl
    | succ k hNk ih => rw [hs, hz k hNk, zero_smul, add_zero, ih]
  choose N hN using eventually_zero_tail φ hlf
  let g (x : X) := (pref (N x)).1 x
  have hst (x : X) (k : ℕ) (hk : N x ≤ k) :
      g =ᶠ[𝓝 x] (pref k).1 := by
    refine (hN x).mono fun y hy => ?_
    let L := max k (N y)
    have e₁ := hstable y (N y) L (le_max_right _ _) (mem_of_mem_nhds (hN y))
    have e₂ := hstable y (N x) L (hk.trans (le_max_left _ _)) hy
    have e₃ := hstable y (N x) k hk hy
    exact e₁.symm.trans (e₂.trans e₃.symm)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y e
    by_contra hxy
    obtain ⟨j, hj⟩ := hsep x y hxy
    let k := max (j+1) (max (N x) (N y))
    have he : (pref k).1 x = (pref k).1 y :=
      ((hst x k ((le_max_left _ _).trans (le_max_right _ _))).eq_of_nhds).symm.trans
        (e.trans ((hst y k ((le_max_right _ _).trans (le_max_right _ _))).eq_of_nhds))
    have H (l : ℕ) (hl : j+1 ≤ l) : (pref l).1 x ≠ (pref l).1 y := by
      induction l, hl using Nat.le_induction with
      | base => exact hsP j x y (Or.inr hj)
      | succ l hl ih => exact hsP l x y (Or.inl ih)
    exact H k (le_max_left _ _) he
  · intro i p hp
    exact ((pref (N (ψ i p))).2 i p hp).congr_of_eventuallyEq
      ((hst (ψ i p) _ le_rfl).comp_tendsto (hψ i p hp))
  · intro i p hp
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro v hv
    change v = 0
    by_contra hv'
    obtain ⟨j, hj⟩ := htan i p v hp hv'
    let k := max (j+1) (N (ψ i p))
    have ev : g ∘ ψ i =ᶠ[𝓝 p] (pref k).1 ∘ ψ i :=
      (hst (ψ i p) k (le_max_right _ _)).comp_tendsto (hψ i p hp)
    have H (l : ℕ) (hl : j+1 ≤ l) : fderiv ℝ ((pref l).1 ∘ ψ i) p v ≠ 0 := by
      induction l, hl using Nat.le_induction with
      | base => exact hsT j i p v hp (Or.inr hj)
      | succ l hl ih => exact hsT l i p v hp (Or.inl ih)
    have he : fderiv ℝ (g ∘ ψ i) p v = 0 := LinearMap.mem_ker.mp hv
    exact H k (le_max_left _ _) (by rw [← ev.fderiv_eq]; exact he)




section Manifold
open scoped Manifold
open Function IsManifold
noncomputable section

abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EE n) M] [IsManifold (𝓘(ℝ, EE n)) ∞ M]

private def scalarProbe {ι : Type*} (b : SmoothBumpCovering ι (𝓘(ℝ, EE n)) M)
    (i : ι × Option (Fin n)) (x : M) : ℝ :=
  match i.2 with
  | none => b i.1 x
  | some k => EuclideanSpace.proj k (b i.1 x • extChartAt (𝓘(ℝ, EE n)) (b.c i.1) x)

private theorem scalarProbe_smooth {ι : Type*} (b : SmoothBumpCovering ι (𝓘(ℝ, EE n)) M)
    (i : ι × Option (Fin n)) :
    ContMDiff (𝓘(ℝ, EE n)) (𝓘(ℝ, ℝ)) ∞ (scalarProbe b i) := by
  rcases i with ⟨i, k⟩
  cases k with
  | none => exact (b i).contMDiff
  | some k =>
    exact (EuclideanSpace.proj k).contDiff.contMDiff.comp
      ((b i).contMDiff_smul contMDiffOn_extChartAt)

private theorem scalarProbe_support {ι : Type*} (b : SmoothBumpCovering ι (𝓘(ℝ, EE n)) M)
    (i : ι × Option (Fin n)) : support (scalarProbe b i) ⊆ support (b i.1) := by
  rcases i with ⟨i, k⟩
  intro x hx
  by_contra h
  have hz : b i x = 0 := by simpa only [mem_support, not_not] using h
  cases k <;> simp [scalarProbe, hz] at hx

private theorem scalarProbe_separates {ι : Type*} (b : SmoothBumpCovering ι (𝓘(ℝ, EE n)) M)
    (x y : M) (hne : x ≠ y) : ∃ i, scalarProbe b i x ≠ scalarProbe b i y := by
  by_contra! h
  let i := b.ind x (mem_univ x)
  have eₓ : b i x = 1 := b.apply_ind x (mem_univ x)
  have e_y : b i y = 1 :=
    ((h (i, none)).symm : b i y = b i x).trans eₓ
  have hxy : extChartAt (𝓘(ℝ, EE n)) (b.c i) x = extChartAt (𝓘(ℝ, EE n)) (b.c i) y := by
    ext k
    have e := h (i, some k)
    simpa only [scalarProbe, eₓ, e_y, one_smul, EuclideanSpace.coe_proj] using e
  exact hne ((extChartAt (𝓘(ℝ, EE n)) (b.c i)).injOn
    (b.mem_extChartAt_source_of_eq_one eₓ) (b.mem_extChartAt_source_of_eq_one e_y) hxy)

private theorem scalarProbe_tangent {ι : Type*} (b : SmoothBumpCovering ι (𝓘(ℝ, EE n)) M)
    (x : M) (v : TangentSpace (𝓘(ℝ, EE n)) x) (hv : v ≠ 0) :
    ∃ i, mfderiv (𝓘(ℝ, EE n)) (𝓘(ℝ, ℝ)) (scalarProbe b i) x v ≠ 0 := by
  by_contra! h
  let i := b.ind x (mem_univ x)
  have eₓ : b i x = 1 := b.apply_ind x (mem_univ x)
  have hsrc : x ∈ (chartAt (EE n) (b.c i)).source :=
    b.mem_chartAt_source_of_eq_one eₓ
  have hzero : (mfderiv (𝓘(ℝ, EE n)) (𝓘(ℝ, EE n)) (chartAt (EE n) (b.c i)) x) v = 0 := by
    change (show EE n from (mfderiv (𝓘(ℝ, EE n)) (𝓘(ℝ, EE n))
      (chartAt (EE n) (b.c i)) x) v) = (0 : EE n)
    ext k
    have he : scalarProbe b (i, some k) =ᶠ[𝓝 x]
        (EuclideanSpace.proj k) ∘ (chartAt (EE n) (b.c i)) := by
      refine (b.eventuallyEq_one x (mem_univ x)).mono fun y hy => ?_
      have hy' : b i y = 1 := hy
      simp only [scalarProbe, hy', one_smul, Function.comp_apply]
      rfl
    have hk := h (i, some k)
    rw [he.mfderiv_eq, mfderiv_comp _ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.mdifferentiableAt
      ((mdifferentiable_chart (b.c i)).mdifferentiableAt hsrc),
      ContinuousLinearMap.mfderiv_eq] at hk
    exact hk
  exact hv ((mdifferentiable_chart (b.c i)).mfderiv_injective hsrc
    (hzero.trans ((mfderiv (𝓘(ℝ, EE n)) (𝓘(ℝ, EE n)) (chartAt (EE n) (b.c i)) x).map_zero).symm))



variable [SecondCountableTopology M]

/-- Weak Whitney embedding input: a smooth injective immersion into
real dimension 2n+1, before requiring properness. -/
theorem exists_injective_immersion_euclidean :
    ∃ g : M → EE (2*n+1), ContMDiff (𝓘(ℝ, EE n)) (𝓘(ℝ, EE (2*n+1))) ∞ g ∧ Function.Injective g ∧
      ∀ x : M, Function.Injective (mfderiv (𝓘(ℝ, EE n)) (𝓘(ℝ, EE (2*n+1))) g x) := by
  classical
  let I := 𝓘(ℝ, EE n)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EE n) M
  obtain ⟨ι, b, -⟩ := SmoothBumpCovering.exists_isSubordinate I (s := (Set.univ : Set M))
    (U := fun _ => Set.univ) isClosed_univ (fun _ _ => univ_mem)
  letI := b.locallyFinite.encodable fun i => (b i).nonempty_support
  let U (i : ι) := (chartAt (EE n) (b.c i)).target
  let ψ (i : ι) : EE n → M := (chartAt (EE n) (b.c i)).symm
  let φ (j : ℕ) : M → ℝ :=
    match Encodable.decode₂ (ι × Option (Fin n)) j with
    | none => fun _ => 0
    | some q => scalarProbe b q
  have φ_enc (q : ι × Option (Fin n)) : φ (Encodable.encode q) = scalarProbe b q := by
    simp [φ, Encodable.decode₂_encode]
  have hsm (j : ℕ) : ContMDiff I (𝓘(ℝ, ℝ)) ∞ (φ j) := by
    unfold φ
    split
    · exact contMDiff_const
    · exact scalarProbe_smooth b _
  have cover (x : M) : ∃ i p, p ∈ U i ∧ ψ i p = x := by
    let i := b.ind x (mem_univ x)
    have hs := b.mem_chartAt_ind_source x (mem_univ x)
    exact ⟨i, chartAt (EE n) (b.c i) x, (chartAt (EE n) (b.c i)).map_source hs,
      (chartAt (EE n) (b.c i)).left_inv hs⟩
  have hc (i : ι) (p : EE n) (hp : p ∈ U i) : ContMDiffAt I I ∞ (ψ i) p :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (b.c i)) hp
  have hf (i : ι) (p : EE n) (hp : p ∈ U i) : ContinuousAt (ψ i) p :=
    (hc i p hp).continuousAt
  have hφ (j : ℕ) (i : ι) (p : EE n) (hp : p ∈ U i) :
      ContDiffAt ℝ ∞ (φ j ∘ ψ i) p :=
    ((hsm j).contMDiffAt.comp p (hc i p hp)).contDiffAt
  have hl : LocallyFinite (fun j => support (φ j)) := by
    intro x
    obtain ⟨t, ht, htfin⟩ := b.locallyFinite x
    refine ⟨t, ht, ((htfin.prod (Set.toFinite
      (Set.univ : Set (Option (Fin n))))).image
        (Encodable.encode : ι × Option (Fin n) → ℕ)).subset ?_⟩
    intro j hj
    obtain ⟨y, hy, hyt⟩ := hj
    cases he : Encodable.decode₂ (ι × Option (Fin n)) j with
    | none => simp [φ,he] at hy
    | some q =>
      refine ⟨q, ⟨⟨y, scalarProbe_support b q ?_, hyt⟩, trivial⟩,
        Encodable.decode₂_eq_some.mp he⟩
      simpa only [φ, he] using hy
  have hsep (x y : M) (h : x ≠ y) : ∃ j, φ j x ≠ φ j y := by
    obtain ⟨q,hq⟩ := scalarProbe_separates b x y h
    exact ⟨Encodable.encode q, by rwa [φ_enc]⟩
  have DJ (i : ι) (p : EE n) (hp : p ∈ U i) :
      Function.Bijective (mfderiv I I (ψ i) p) :=
    (mdifferentiable_chart (b.c i)).symm.mfderiv_bijective hp
  have htan (i : ι) (p v : EE n) (hp : p ∈ U i) (hv : v ≠ 0) :
      ∃ j, fderiv ℝ (φ j ∘ ψ i) p v ≠ 0 := by
    have hv' : (mfderiv I I (ψ i) p) v ≠ 0 := fun e =>
      hv ((DJ i p hp).injective (e.trans ((mfderiv I I (ψ i) p).map_zero).symm))
    obtain ⟨q,hq⟩ := scalarProbe_tangent b (ψ i p) _ hv'
    use Encodable.encode q
    have hG : MDifferentiableAt I (𝓘(ℝ, ℝ)) (scalarProbe b q) (ψ i p) :=
      (scalarProbe_smooth b q).mdifferentiableAt (by simp)
    have hψ : MDifferentiableAt I I (ψ i) p := (hc i p hp).mdifferentiableAt (by simp)
    rw [φ_enc, ← mfderiv_eq_fderiv, mfderiv_comp _ hG hψ]
    exact hq
  have hdim : Module.finrank ℝ (EE n × EE n) < Module.finrank ℝ (EE (2*n+1)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega
  obtain ⟨g, hg, hs, hd⟩ := embed_from_probes U ψ cover hf φ hφ hl hsep htan hdim
  have hh (x : M) : ContMDiffAt I (𝓘(ℝ, EE (2*n+1))) ∞ g x := by
    obtain ⟨i, p, hp, rfl⟩ := cover x
    let e := chartAt (EE n) (b.c i)
    have hx : ψ i p ∈ e.source := e.map_target hp
    have hp' : e (ψ i p) = p := e.right_inv hp
    have hchart : ContMDiffAt I I ∞ e (ψ i p) :=
      (contMDiffOn_chart (x := b.c i)).contMDiffAt (e.open_source.mem_nhds hx)
    have hj : ContMDiffAt I (𝓘(ℝ, EE (2*n+1))) ∞ (g ∘ ψ i) (e (ψ i p)) :=
      hp'.symm ▸ (hs i p hp).contMDiffAt
    apply (hj.comp _ hchart).congr_of_eventuallyEq
    exact Filter.mem_of_superset (e.open_source.mem_nhds hx) fun y hy => congrArg g (e.left_inv hy).symm
  refine ⟨g, hh, hg, fun x => ?_⟩
  obtain ⟨i,p,hp,rfl⟩ := cover x
  have h_comp := hd i p hp
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ ((hh (ψ i p)).mdifferentiableAt (by simp))
    ((hc i p hp).mdifferentiableAt (by simp))] at h_comp
  exact (Function.Injective.of_comp_iff' _ (DJ i p hp)).mp h_comp

end
end Manifold
end MO131802





open Set Filter Topology Function
open scoped Manifold ContDiff

namespace MO131802
noncomputable section

abbrev EU (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EU n) M] [IsManifold (𝓘(ℝ, EU n)) ∞ M]

/-- Every second-countable finite-dimensional smooth manifold admits a smooth
scalar function with compact sublevel sets. -/
theorem exists_smooth_proper_exhaustion :
    ∃ h : M → ℝ, ContMDiff (𝓘(ℝ, EU n)) (𝓘(ℝ, ℝ)) ∞ h ∧ ∀ R : ℝ, IsCompact (h ⁻¹' Iic R) := by
  classical
  let I := 𝓘(ℝ, EU n)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EU n) M
  obtain ⟨ι, b, -⟩ := SmoothBumpCovering.exists_isSubordinate I (s := (Set.univ : Set M))
    (U := fun _ => Set.univ) isClosed_univ (fun _ _ => univ_mem)
  letI := b.locallyFinite.encodable fun i => (b i).nonempty_support
  let ρ := b.toSmoothPartitionOfUnity
  let w (i : ι) (_ : M) : ℝ := Encodable.encode i
  let h (x : M) : ℝ := ∑ᶠ i, ρ i x • w i x
  have hs : ContMDiff I (𝓘(ℝ, ℝ)) ∞ h := ρ.contMDiff_finsum_smul (fun i x hx => contMDiffAt_const)
  refine ⟨h, hs, fun R => ?_⟩
  obtain ⟨N, hNR⟩ := exists_nat_gt R
  let L := {i : ι // Encodable.encode i ≤ N}
  haveI : Finite L :=
    Finite.of_injective (fun i : L => (⟨Encodable.encode i.1, Nat.lt_succ_of_le i.2⟩ : Fin (N+1)))
      (fun a c e => Subtype.ext (Encodable.encode_injective (congrArg Fin.val e)))
  let K : Set M := ⋃ i : L, tsupport (b i.1)
  have hK : IsCompact K := isCompact_iUnion fun i => (b i.1).hasCompactSupport
  apply hK.of_isClosed_subset (isClosed_Iic.preimage hs.continuous)
  intro x hx
  by_contra hn
  have hi (i : ι) (hi : i ∈ ρ.finsupport x) : N ≤ Encodable.encode i := by
    by_contra hbad
    have hmem : x ∈ support (ρ i) := (ρ.mem_finsupport x).mp hi
    exact hn (mem_iUnion.2 ⟨⟨i, by omega⟩,
      subset_closure (b.support_toSmoothPartitionOfUnity_subset _ hmem)⟩)
  have hle := Finset.sum_le_sum fun i hi' =>
    mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ w i x by change (N : ℝ) ≤ (Encodable.encode i : ℝ); exact_mod_cast hi i hi') (ρ.nonneg i x)
  rw [← Finset.sum_mul, ρ.sum_finsupport x (mem_univ x), one_mul] at hle
  have hle' : (N : ℝ) ≤ h x := by
    change _ ≤ ∑ᶠ i, ρ i x • w i x
    rw [← ρ.sum_finsupport_smul_eq_finsum]
    exact hle
  exact (not_lt_of_ge (hle'.trans hx)) hNR

end
end MO131802




open Set Function Filter Topology IsManifold
open scoped Manifold ContDiff

namespace MO131802
noncomputable section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EE n) M] [IsManifold (𝓘(ℝ, EE n)) ∞ M]

/-- A proper smooth immersion in fixed Euclidean dimension, and a norm-one
linear functional selecting a constant homogeneous coordinate. -/
theorem exists_homogeneous_embedding :
    ∃ (w : M → EE (2*n+3)) (ℓ : EE (2*n+3) →L[ℝ] ℝ),
      Topology.IsClosedEmbedding w ∧
      ContMDiff (𝓘(ℝ, EE n)) (𝓘(ℝ, EE (2*n+3))) ∞ w ∧
      (∀ x, ℓ (w x) = 1) ∧ (∀ v, |ℓ v| ≤ ‖v‖) ∧
      (∀ x, ∃ A : OpenPartialHomeomorph M (EE n), x ∈ A.source ∧
        A ∈ IsManifold.maximalAtlas (𝓘(ℝ, EE n)) ∞ M ∧
        (∀ᶠ u in 𝓝 (A x), ContDiffAt ℝ ∞ (w ∘ A.symm) u) ∧
        Function.Injective (fderiv ℝ (w ∘ A.symm) (A x))) := by
  let I := 𝓘(ℝ, EE n)
  let V₀ := EE (2*n+1)
  let V := EE (2*n+3)
  let W := V₀ × ℝ × ℝ
  let L : W ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by
    simp [W, V, V₀, Module.finrank_prod])
  let q : W →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ V₀ (ℝ × ℝ))
  let r : V →L[ℝ] ℝ := q.comp L.symm.toContinuousLinearMap
  have hr : r ≠ 0 := by
    intro h
    have e : r (L (0, 0, 1)) = 1 := by
      change q (L.symm (L (0, 0, 1))) = 1
      rw [L.symm_apply_apply]
      rfl
    rw [h] at e
    simp at e
  let s := ‖r‖
  have hs : 0 < s := norm_pos_iff.mpr hr
  let J : V ≃L[ℝ] V := (LinearEquiv.smulOfNeZero ℝ V s hs.ne').toContinuousLinearEquiv
  let P : W ≃L[ℝ] V := L.trans J
  let ℓ : V →L[ℝ] ℝ := s⁻¹ • r
  have hℓ (v : V) : |ℓ v| ≤ ‖v‖ := by
    have hh := r.le_opNorm v
    change |s⁻¹ * r v| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
  obtain ⟨g, hg, hgi, hgd⟩ := exists_injective_immersion_euclidean (M := M) (n := n)
  obtain ⟨h, hh, hhc⟩ := exists_smooth_proper_exhaustion (M := M) (n := n)
  let B : M → W := fun x => (g x, h x, 1)
  let w : M → V := P ∘ B
  have hb : ContMDiff I (𝓘(ℝ, W)) ∞ B :=
    hg.prodMk_space (hh.prodMk_space contMDiff_const)
  have hw : ContMDiff I (𝓘(ℝ, V)) ∞ w := P.contDiff.contMDiff.comp hb
  have hproper : IsProperMap h := isProperMap_iff_isCompact_preimage.mpr
    ⟨hh.continuous, fun {K} hK => by
      obtain ⟨R, hR⟩ := hK.bddAbove
      exact (hhc R).of_isClosed_subset (hK.isClosed.preimage hh.continuous)
        (fun x hx => hR hx)⟩
  have hbproper : IsProperMap B := isProperMap_of_comp_of_t2 hb.continuous
    (continuous_fst.comp continuous_snd) hproper
  have hwproper : IsProperMap w := P.toHomeomorph.isProperMap.comp hbproper
  have hwi : Injective w := P.injective.comp (fun x y e => hgi (congrArg Prod.fst e))
  have hwe : Topology.IsClosedEmbedding w :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hw.continuous hwi hwproper.isClosedMap
  have hwp (x : M) : ℓ (w x) = 1 := by
    have eq : w x = s • L (B x) := rfl
    rw [eq]
    change s⁻¹ * r (s • L (B x)) = 1
    rw [map_smul]
    have e : r (L (B x)) = 1 := by
      change q (L.symm (L (B x))) = 1
      rw [L.symm_apply_apply]
      rfl
    rw [e]
    change s⁻¹ * (s * 1) = 1
    simp [hs.ne']
  have hbd (x : M) : Injective (mfderiv I (𝓘(ℝ, W)) B x) := by
    let fst := ContinuousLinearMap.fst ℝ V₀ (ℝ × ℝ)
    have hPg : mfderiv I (𝓘(ℝ, V₀)) g x = fst.comp (mfderiv I (𝓘(ℝ, W)) B x) := by
      change mfderiv I (𝓘(ℝ, V₀)) (fst ∘ B) x = _
      rw [mfderiv_comp _ fst.differentiableAt.mdifferentiableAt (hb.mdifferentiableAt (by simp)),
        ContinuousLinearMap.mfderiv_eq] <;> rfl
    intro a d e
    apply hgd x
    rw [hPg]
    exact congrArg fst e
  have hwd (x : M) : Injective (mfderiv I (𝓘(ℝ, V)) w x) := by
    unfold w
    rw [mfderiv_comp _ P.differentiableAt.mdifferentiableAt
      (hb.mdifferentiableAt (by simp)), P.mfderiv_eq]
    exact P.injective.comp (hbd x)
  refine ⟨w, ℓ, hwe, hw, hwp, hℓ, fun x => ?_⟩
  let A := chartAt (EE n) x
  have hx : x ∈ A.source := mem_chart_source (EE n) x
  have hAx : A x ∈ A.target := A.map_source hx
  have hAs (u : EE n) (hu : u ∈ A.target) : ContMDiffAt I I ∞ A.symm u :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hu
  refine ⟨A,hx,chart_mem_maximalAtlas x, ?_, ?_⟩
  · refine Filter.mem_of_superset (A.open_target.mem_nhds hAx) fun u hu => ?_
    exact (hw.contMDiffAt.comp u (hAs u hu)).contDiffAt
  · rw [← mfderiv_eq_fderiv, mfderiv_comp _
      (hw.mdifferentiableAt (by simp)) ((hAs _ hAx).mdifferentiableAt (by simp))]
    exact (hwd _).comp ((mdifferentiable_chart x).symm.mfderiv_injective hAx)

end
end MO131802



open Set Filter Topology Function Manifold
open scoped ContDiff Manifold Topology
namespace MO131802

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Extend an injective linear map with a fixed-dimensional complement. -/
theorem split_chart_derivative (J : E →L[ℝ] W) (hJ : Injective J) :
    ∃ e : (E × (Fin (Module.finrank ℝ W - Module.finrank ℝ E) → ℝ)) ≃L[ℝ] W,
      ∀ x, e (x, 0) = J x := by
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (LinearMap.range J.toLinearMap)
  let j := LinearEquiv.ofInjective J.toLinearMap hJ
  let p := Submodule.prodEquivOfIsCompl _ _ hP
  have hp : Module.finrank ℝ (Fin (Module.finrank ℝ W - Module.finrank ℝ E) → ℝ) =
      Module.finrank ℝ P := by
    have h := p.finrank_eq
    rw [Module.finrank_prod, ← j.finrank_eq] at h
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let k := LinearEquiv.ofFinrankEq _ _ hp
  refine ⟨((j.prodCongr k).trans p).toContinuousLinearEquiv, fun x => ?_⟩
  change (j x : W) + (k 0 : W) = J x
  rw [map_zero, Submodule.coe_zero, add_zero]
  rfl

/-- Restrict the local inverse theorem to a neighborhood on which both
coordinate changes are smooth, not just smooth at the distinguished point. -/
theorem ambient_chart_of_identity_derivative (H : W → W) (z : W)
    (hs : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ H y)
    (hd : HasFDerivAt H (ContinuousLinearMap.id ℝ W) z) :
    ∃ K : OpenPartialHomeomorph W W, z ∈ K.source ∧ (K : W → W) = H ∧
      K.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, W) ∞ W := by
  let e := ContinuousLinearEquiv.refl ℝ W
  have hde : HasFDerivAt H (e : W →L[ℝ] W) z := hd
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L := hs.self_of_nhds.toOpenPartialHomeomorph H hde h0
  have hz : z ∈ L.source := hs.self_of_nhds.mem_toOpenPartialHomeomorph_source hde h0
  have hU : ∀ᶠ y in 𝓝 z, fderiv ℝ H y ∈
      range ((↑) : (W ≃L[ℝ] W) → W →L[ℝ] W) := by
    apply hs.self_of_nhds.continuousAt_fderiv h0
    rw [hde.fderiv]
    exact e.nhds
  obtain ⟨S, hS, ho, hzS⟩ := mem_nhds_iff.mp (hs.and hU)
  let K := L.restr S
  have hK (x : W) (hx : x ∈ K.source) : ContDiffAt ℝ ∞ H x ∧
      fderiv ℝ H x ∈ range ((↑) : (W ≃L[ℝ] W) → W →L[ℝ] W) :=
    hS (interior_subset hx.2)
  refine ⟨K, ⟨hz, ho.interior_eq.symm ▸ hzS⟩, rfl, ?_⟩
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    intro x hx
    obtain ⟨hc, e', he'⟩ := hK _ (K.map_target hx)
    have h' : HasFDerivAt H (e' : W →L[ℝ] W) (K.symm x) := by
      rw [he']
      exact (hc.differentiableAt (by simp)).hasFDerivAt
    exact (K.contDiffAt_symm hx h' hc).contDiffWithinAt
  · rw [contMDiffOn_iff_contDiffOn]
    exact fun x hx => (hK x hx).1.contDiffWithinAt

/-- Straighten a parametrization by extending it to a local diffeomorphism
whose derivative is the identity on the full ambient space. -/
theorem straighten_chart (f : E → W) (p : E)
    (hs : ∀ᶠ u in 𝓝 p, ContDiffAt ℝ ∞ f u)
    (hj : Injective (fderiv ℝ f p)) :
    ∃ (e : (E × (Fin (Module.finrank ℝ W - Module.finrank ℝ E) → ℝ)) ≃L[ℝ] W)
      (K : OpenPartialHomeomorph W W), e (p, 0) ∈ K.source ∧
      (∀ u, K (e (u, 0)) = f u) ∧
      K.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, W) ∞ W := by
  let F := Fin (Module.finrank ℝ W - Module.finrank ℝ E) → ℝ
  let J := fderiv ℝ f p
  obtain ⟨e, he⟩ := split_chart_derivative J hj
  let P : W →L[ℝ] E := (ContinuousLinearMap.fst ℝ E F).comp e.symm.toContinuousLinearMap
  have heP (u : E) : P (e (u, 0)) = u := by
    change (e.symm (e (u, 0))).1 = u
    rw [e.symm_apply_apply]
  let H := fun z : W => z + (f (P z) - J (P z))
  have hHs : ∀ᶠ z in 𝓝 (e (p, 0)), ContDiffAt ℝ ∞ H z := by
    have hs' : ∀ᶠ u in 𝓝 (P (e (p, 0))), ContDiffAt ℝ ∞ f u := by rwa [heP]
    filter_upwards [P.continuous.continuousAt.eventually hs'] with z hz
    exact contDiffAt_id.add ((hz.comp z P.contDiff.contDiffAt).sub
      (J.contDiff.contDiffAt.comp z P.contDiff.contDiffAt))
  have hHd : HasFDerivAt H (ContinuousLinearMap.id ℝ W) (e (p, 0)) := by
    have hfs : HasFDerivAt f J (P (e (p, 0))) := by
      rw [heP]
      exact (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h := (hasFDerivAt_id (𝕜 := ℝ) (e (p, 0))).add
      ((hfs.comp _ P.hasFDerivAt).sub (J.hasFDerivAt.comp _ P.hasFDerivAt))
    rw [sub_self, add_zero] at h
    exact h
  obtain ⟨K, hK, hKH, hK'⟩ := ambient_chart_of_identity_derivative H _ hHs hHd
  refine ⟨e, K, hK, fun u => ?_, hK'⟩
  rw [hKH]
  dsimp only [H]
  rw [heP, he]
  abel

section Immersion
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- A full-rank parametrization around each point gives a smooth immersion,
with a common model for the complements even across disconnected components. -/
theorem immersion_of_chart_rank (g : M → W)
    (hr : ∀ x : M, ∃ A : OpenPartialHomeomorph M E, x ∈ A.source ∧
      A ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      (∀ᶠ u in 𝓝 (A x), ContDiffAt ℝ ∞ (g ∘ A.symm) u) ∧
      Injective (fderiv ℝ (g ∘ A.symm) (A x))) :
    IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g := by
  let F := Fin (Module.finrank ℝ W - Module.finrank ℝ E) → ℝ
  apply IsImmersionOfComplement.isImmersion (F := F)
  intro x
  obtain ⟨A, hx, hA, hs, hj⟩ := hr x
  obtain ⟨e, K, hK, hKe, hA'⟩ := straighten_chart _ _ hs hj
  let B := A.source ∩ (fun y => e (A y, 0)) ⁻¹' K.source
  have hB : IsOpen B := by
    have hc : ContinuousOn (fun y => e (A y, 0)) A.source :=
      e.continuous.comp_continuousOn (A.continuousOn.prodMk continuousOn_const)
    exact hc.isOpen_inter_preimage A.open_source K.open_source
  have hb : x ∈ (A.restr B).source := by
    rw [OpenPartialHomeomorph.restr_source, hB.interior_eq]
    exact ⟨hx, hx, hK⟩
  have hAB : A.restr B ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) hA hB
  have hmaps (y : M) (hy : y ∈ (A.restr B).source) : g y ∈ K.target := by
    rw [OpenPartialHomeomorph.restr_source, hB.interior_eq] at hy
    have h : K (e (A y, 0)) ∈ K.target := K.map_source hy.2.2
    rwa [hKe, comp_apply, A.left_inv hy.1] at h
  refine IsImmersionAtOfComplement.mk_of_charts e (A.restr B) K.symm hb
    (hmaps x hb) hAB hA' (fun {y} hy => hmaps y hy) ?_
  intro u hu
  rw [OpenPartialHomeomorph.extend_target] at hu
  have h : u ∈ (A.restr B).target := hu.1
  rw [OpenPartialHomeomorph.restr_target, hB.interior_eq] at h
  have h' : e (A (A.symm u), 0) ∈ K.source := h.2.2
  rw [A.right_inv h.1] at h'
  change K.symm ((g ∘ A.symm) u) = e (u, 0)
  rw [← hKe, K.left_inv h']

/-- A topological embedding with full chart rank is a smooth embedding. -/
theorem embedding_of_chart_rank (g : M → W) (h : IsEmbedding g)
    (hr : ∀ x : M, ∃ A : OpenPartialHomeomorph M E, x ∈ A.source ∧
      A ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      (∀ᶠ u in 𝓝 (A x), ContDiffAt ℝ ∞ (g ∘ A.symm) u) ∧
      Injective (fderiv ℝ (g ∘ A.symm) (A x))) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g :=
  ⟨immersion_of_chart_rank g hr, h⟩

/-- For globally smooth maps only the rank condition remains. -/
theorem smooth_embedding_of_chart_rank [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : M → W) (h : IsEmbedding g) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g)
    (hr : ∀ x : M, ∃ A : OpenPartialHomeomorph M E, x ∈ A.source ∧
      A ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      Injective (fderiv ℝ (g ∘ A.symm) (A x))) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g := by
  apply embedding_of_chart_rank g h
  intro x
  obtain ⟨A, hx, hA, hj⟩ := hr x
  refine ⟨A, hx, hA, ?_, hj⟩
  filter_upwards [A.open_target.mem_nhds (A.map_source hx)] with u hu
  exact contMDiffAt_iff_contDiffAt.mp
    ((hg _).comp u (contMDiffAt_symm_of_mem_maximalAtlas hA hu))

end Immersion
end MO131802



open Set Filter Topology Function Metric
open scoped ContDiff Manifold Topology
namespace MO131802

variable {V : Type} [NormedAddCommGroup V] 

/-- A pointwise lower bound that is locally bounded away from zero
has a common positive lower bound on a compact set. -/
theorem compact_lower_bound (b : V → ℝ)
    (hb : ∀ z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 z, c ≤ b x)
    {s : Set V} (hs : IsCompact s) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, c ≤ b x := by
  apply hs.induction_on (p := fun t => ∃ c : ℝ, 0 < c ∧ ∀ x ∈ t, c ≤ b x)
  · exact ⟨1, by simp⟩
  · rintro t u htu ⟨c, hc, h⟩
    exact ⟨c, hc, fun x hx => h x (htu hx)⟩
  · rintro t u ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    refine ⟨min c d, lt_min hc hd, ?_⟩
    rintro x (hx | hx)
    · exact (min_le_left _ _).trans (h x hx)
    · exact (min_le_right _ _).trans (h' x hx)
  · intro x _
    obtain ⟨c, hc, hh⟩ := hb x
    exact ⟨{y | c ≤ b y}, nhdsWithin_le_nhds hh, c, hc, fun _ hx => hx⟩

variable [NormedSpace ℝ V]

theorem d_smul_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : V → Y} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    fderiv ℝ (c • f) = c • fderiv ℝ f := by
  ext1 x
  exact (((hf.differentiable (by simp)) x).hasFDerivAt.const_smul c).fderiv

theorem d_add_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : V → Y} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    fderiv ℝ (f + g) = fderiv ℝ f + fderiv ℝ g := by
  ext1 x
  exact (((hf.differentiable (by simp)) x).hasFDerivAt.add
    ((hg.differentiable (by simp)) x).hasFDerivAt).fderiv

variable [FiniteDimensional ℝ V]

theorem scale_tiny_piece (b : V → ℝ)
    (hb : ∀ z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 z, c ≤ b x)
    (R : ℝ) (f : V → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x z, ‖x‖ ≤ R → ‖x - z‖ ≤ 1 →
      ‖(c • f) x‖ ≤ b z / 2 ∧ ‖fderiv ℝ (c • f) x‖ ≤ b z / 2 ∧
      ‖fderiv ℝ (fderiv ℝ (c • f)) x‖ ≤ b z / 2 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 := h1.continuous_fderiv (by simp)
  let J (x : V) := ‖f x‖ + ‖fderiv ℝ f x‖ + ‖fderiv ℝ (fderiv ℝ f) x‖
  have hc : Continuous J := (hf.continuous.norm.add h1.continuous.norm).add h2.norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨d, hd, hd'⟩ := compact_lower_bound b hb (isCompact_closedBall (0 : V) (R + 1))
  let c := (d / 2) / (|C| + 1)
  have hc' : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc', fun x z hx hxz => ?_⟩
  have hz : d ≤ b z := by
    apply hd' z
    rw [mem_closedBall, dist_zero_right]
    have h := norm_add_le x (z - x)
    rw [add_sub_cancel, norm_sub_rev] at h
    linarith
  have hxJ : J x ≤ |C| + 1 := by
    have h := hC x (mem_closedBall_zero_iff.mpr hx)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans <| h.trans <| (le_abs_self _).trans (by linarith)
  have hbound (a : ℝ) (ha : a ≤ J x) : c * a ≤ b z / 2 := by
    calc
      _ ≤ c * (|C| + 1) := mul_le_mul_of_nonneg_left (ha.trans hxJ) hc'.le
      _ = d / 2 := div_mul_cancel₀ _ (by positivity)
      _ ≤ b z / 2 := by linarith
  rw [d_smul_smooth hf, d_smul_smooth h1]
  have bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (a : Y) (ha : ‖a‖ ≤ J x) : ‖c • a‖ ≤ b z / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc']
    exact hbound _ ha
  have hn := norm_nonneg (f x)
  have hn' := norm_nonneg (fderiv ℝ f x)
  have hn'' := norm_nonneg (fderiv ℝ (fderiv ℝ f) x)
  exact ⟨bound (f x) (by unfold J; linarith),
    bound (fderiv ℝ f x) (by unfold J; linarith),
    bound (fderiv ℝ (fderiv ℝ f) x) (by unfold J; linarith)⟩

/-- A smooth partition in which locally just two neighboring indices are needed. -/
theorem annulus_partition (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ f : SmoothPartitionOfUnity ℕ 𝓘(ℝ, V) V,
      ∀ x, ∃ i : ℕ, ‖x‖ ≤ (i : ℝ) + 1 ∧
        ∀ᶠ y in 𝓝 x, f.finsupport y ⊆ ({i, i + 1} : Finset ℕ) := by
  let U (i : ℕ) := {x : V | (i : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (i : ℝ) + 1}
  have ho (i : ℕ) : IsOpen (U i) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hu : univ ⊆ ⋃ i, U i := by
    intro x _
    refine mem_iUnion.mpr ⟨⌊‖x‖⌋₊, ?_, Nat.lt_floor_add_one _⟩
    linarith [Nat.floor_le (norm_nonneg x)]
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) isClosed_univ U ho hu
  refine ⟨f, fun x => ⟨⌊‖x‖⌋₊, (Nat.lt_floor_add_one _).le, ?_⟩⟩
  filter_upwards [f.eventually_fintsupport_subset x] with y hy
  intro j hj
  have hj' := hf j ((f.mem_fintsupport_iff x j).mp (hy (f.finsupport_subset_fintsupport y hj)))
  change (j : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (j : ℝ) + 1 at hj'
  have hlo : ⌊‖x‖⌋₊ < j + 1 := by
    have h : (⌊‖x‖⌋₊ : ℝ) < (j : ℝ) + 1 := (Nat.floor_le (norm_nonneg x)).trans_lt hj'.2
    exact_mod_cast h
  have hhi : j < ⌊‖x‖⌋₊ + 2 := by
    have h : (j : ℝ) < (⌊‖x‖⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one ‖x‖]
    exact_mod_cast h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A smooth positive minorant on the ambient space, including uniform
control of the Hessian throughout the unit ball about each point. -/
theorem tiny_smooth_hessian (b : V → ℝ)
    (hb : ∀ z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 z, c ≤ b x) :
    ∃ h : V → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, 0 < h z) ∧
      ∀ z, h z ≤ b z ∧ ‖fderiv ℝ h z‖ ≤ b z ∧
        ∀ x, ‖x - z‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ b z := by
  obtain ⟨f, hf⟩ := annulus_partition V
  let u (i : ℕ) : V → ℝ := f i
  have hu (i : ℕ) : ContDiff ℝ ∞ (u i) := contMDiff_iff_contDiff.mp (f i).contMDiff
  choose c hc hbound using fun i : ℕ =>
    scale_tiny_piece b hb ((i : ℝ) + 1) (u i) (hu i)
  let g (i : ℕ) := c i • u i
  have hg (i : ℕ) : ContDiff ℝ ∞ (g i) := (hu i).const_smul (c i)
  let h : V → ℝ := fun x => ∑ᶠ i : ℕ, g i x
  have local_rep (x : V) : ∃ i : ℕ, ‖x‖ ≤ (i : ℝ) + 1 ∧
      f i x + f (i + 1) x = 1 ∧ h =ᶠ[𝓝 x] g i + g (i + 1) := by
    obtain ⟨i, hi, he⟩ := hf x
    refine ⟨i, hi, ?_, ?_⟩
    · have he' := f.sum_finsupport' x (mem_univ _) he.self_of_nhds
      rwa [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self i))] at he'
    · filter_upwards [he] with y hy
      have hsub : support (fun j : ℕ => g j y) ⊆ ↑({i, i + 1} : Finset ℕ) := by
        intro j hj
        apply hy
        rw [f.mem_finsupport]
        intro hj'
        apply hj
        change c j • f j y = (0 : ℝ)
        change f j y = 0 at hj'
        rw [hj', smul_zero]
      change ∑ᶠ j : ℕ, g j y = g i y + g (i + 1) y
      rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self i))]
  have hs : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨i, _, _, he⟩ := local_rep x
    exact ((hg i).add (hg (i + 1))).contDiffAt.congr_of_eventuallyEq he
  have hp (x : V) : 0 < h x := by
    obtain ⟨i, _, hsum, he⟩ := local_rep x
    rw [he.self_of_nhds]
    change 0 < c i * f i x + c (i + 1) * f (i + 1) x
    have hf₀ := f.nonneg i x
    have hf₁ := f.nonneg (i + 1) x
    rcases hf₀.eq_or_lt with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hc i).le hf₀)
        (mul_pos (hc _) (by linarith))
    · exact add_pos_of_pos_of_nonneg (mul_pos (hc _) h0) (mul_nonneg (hc _).le hf₁)
  have hjet (x z : V) (hxz : ‖x - z‖ ≤ 1) :
      ‖h x‖ ≤ b z ∧ ‖fderiv ℝ h x‖ ≤ b z ∧ ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ b z := by
    obtain ⟨i, hi, _, he⟩ := local_rep x
    have ha := hbound i x z hi hxz
    have hb' := hbound (i + 1) x z (by push_cast; linarith) hxz
    have bd {Y : Type} [NormedAddCommGroup Y] {a d : Y}
        (h₁ : ‖a‖ ≤ b z / 2) (h₂ : ‖d‖ ≤ b z / 2) : ‖a + d‖ ≤ b z :=
      (norm_add_le _ _).trans (by linarith)
    have hd := he.fderiv (𝕜 := ℝ)
    have hdd := hd.fderiv (𝕜 := ℝ)
    rw [he.self_of_nhds, hd.self_of_nhds, hdd.self_of_nhds, d_add_smooth (hg i) (hg (i + 1)),
      d_add_smooth ((hg i).fderiv_right (m := ∞) (by simp))
        ((hg (i + 1)).fderiv_right (m := ∞) (by simp))]
    simp only [Pi.add_apply]
    exact ⟨bd (Y := ℝ) ha.1 hb'.1, bd (Y := V →L[ℝ] ℝ) ha.2.1 hb'.2.1,
      bd (Y := V →L[ℝ] V →L[ℝ] ℝ) ha.2.2 hb'.2.2⟩
  refine ⟨h, hs, hp, fun z => ?_⟩
  have h₀ := hjet z z (by simp)
  exact ⟨(le_abs_self _).trans h₀.1, h₀.2.1, fun x hx => (hjet x z hx).2.2⟩

/-- The ambient scale can be made positive and as small as required,
with matching first derivative and uniform Taylor error budgets. -/
theorem tiny_smooth (b : V → ℝ)
    (hb : ∀ z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 z, c ≤ b x) :
    ∃ h : V → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, 0 < h z) ∧
      ∀ z, h z ≤ b z ∧ ‖fderiv ℝ h z‖ ≤ b z ∧
        ∀ x, ‖x - z‖ < 1 →
          ‖h x - h z - fderiv ℝ h z (x - z)‖ ≤ b z * ‖x - z‖ ^ 2 := by
  obtain ⟨h, hs, hp, hh⟩ := tiny_smooth_hessian b hb
  refine ⟨h, hs, hp, fun z => ⟨(hh z).1, (hh z).2.1, fun x hx => ?_⟩⟩
  have h1 : ContDiff ℝ ∞ (fderiv ℝ h) := hs.fderiv_right (by simp)
  have hz : z ∈ closedBall z ‖x - z‖ := mem_closedBall_self (norm_nonneg _)
  have hx' : x ∈ closedBall z ‖x - z‖ := mem_closedBall_iff_norm.mpr le_rfl
  have hc := convex_closedBall z ‖x - z‖
  have hbz : 0 ≤ b z := (hp z).le.trans (hh z).1
  rw [sq, ← mul_assoc]
  refine hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun a _ => hs.differentiable (by simp) a) ?_ hz hx'
  intro y hy
  refine le_trans (hc.norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => h1.differentiable (by simp) a)
    (fun a ha => (hh z).2.2 a ((mem_closedBall_iff_norm.mp ha).trans hx.le)) hz hy) ?_
  exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) hbz

end MO131802



open Set Filter Topology Function Manifold
open scoped ContDiff Manifold Topology
namespace MO131802

section Projective
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Radial rescaling of a closed embedded manifold in an affine slice.  The
inverse projection is continuous on the image and smooth near each image point. -/
theorem projective_embedding (w : M → W) (ℓ : W →L[ℝ] ℝ) (h : W → ℝ)
    (hwcl : IsClosed (range w)) (hwe : IsEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ w)
    (hr : ∀ x : M, ∃ A : OpenPartialHomeomorph M E, x ∈ A.source ∧
      A ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      Injective (fderiv ℝ (w ∘ A.symm) (A x)))
    (hℓ : ∀ x, ℓ (w x) = 1) (hs : ContDiff ℝ ∞ h)
    (hp : ∀ v, 0 < h v) (hle : ∀ v, h v ≤ 1) :
    IsClosed (range (fun x => (h (w x))⁻¹ • w x)) ∧
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ (fun x => (h (w x))⁻¹ • w x) := by
  let P : W → W := fun v => (h v)⁻¹ • v
  let F : M → W := P ∘ w
  let R : W → W := fun v => (ℓ v)⁻¹ • v
  let D : W → W := fun v => (max (1 / 2 : ℝ) (ℓ v))⁻¹ • v
  have hP : ContDiff ℝ ∞ P := (hs.inv fun v => (hp v).ne').smul contDiff_id
  have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ F := hP.contMDiff.comp hws
  have hD : Continuous D := by
    have h0 (v : W) : max (1 / 2 : ℝ) (ℓ v) ≠ 0 :=
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'
    exact ((continuous_const.max ℓ.continuous).inv₀ h0).smul continuous_id
  have hL (x : M) : ℓ (F x) = (h (w x))⁻¹ := by
    simp [F, P, hℓ, smul_eq_mul]
  have hone (x : M) : 1 ≤ ℓ (F x) := by
    rw [hL]
    exact (one_le_inv₀ (hp _)).mpr (hle _)
  have hR (x : M) : R (F x) = w x := by
    dsimp only [R]
    rw [hL, inv_inv]
    exact smul_inv_smul₀ (hp _).ne' _
  have hDF (x : M) : D (F x) = w x := by
    dsimp only [D]
    rw [max_eq_right (le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) (hone x))]
    exact hR x
  change IsClosed (range F) ∧ IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ F
  constructor
  · have hrange : range F = D ⁻¹' range w ∩ {v | (P ∘ D) v = id v} := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨⟨x, (hDF x).symm⟩, ?_⟩
        change P (D (F x)) = F x
        rw [hDF]
        rfl
      · rintro ⟨⟨x, hx⟩, he⟩
        refine ⟨x, ?_⟩
        change P (w x) = v
        rw [hx]
        exact he
    rw [hrange]
    exact (hwcl.preimage hD).inter (isClosed_eq (hP.continuous.comp hD) continuous_id)
  · have hFe : IsEmbedding F := by
      apply IsEmbedding.of_comp hF.continuous hD
      rwa [show D ∘ F = w from funext hDF]
    apply smooth_embedding_of_chart_rank F hFe hF
    intro x
    obtain ⟨A, hx, hA, hj⟩ := hr x
    refine ⟨A, hx, hA, ?_⟩
    have hfs : DifferentiableAt ℝ (F ∘ A.symm) (A x) :=
      (contMDiffAt_iff_contDiffAt.mp ((hF _).comp (A x)
        (contMDiffAt_symm_of_mem_maximalAtlas hA (A.map_source hx)))).differentiableAt (by simp)
    have hRs : DifferentiableAt ℝ R ((F ∘ A.symm) (A x)) :=
      (ℓ.differentiableAt.inv (lt_of_lt_of_le zero_lt_one (hone _)).ne').smul differentiableAt_id
    have heq : w ∘ A.symm = R ∘ (F ∘ A.symm) := funext fun u => (hR (A.symm u)).symm
    rw [heq, fderiv_comp _ hRs hfs] at hj
    intro a b hab
    apply hj
    simp only [ContinuousLinearMap.comp_apply, hab]

end Projective
end MO131802


open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace NNReal
namespace MO131802.Balls

/-- A separated part of a bounded sublevel would have its own minimum. -/
lemma connected_ball_of_no_other_min {V : Type*} [MetricSpace V] [ProperSpace V]
    {S : Set V} (hS : IsClosed S) {x : V} (hx : x ∈ S) {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ S, z ≠ x → dist z x < r → ¬ IsLocalMinOn (fun y => dist y x) S z) :
    IsConnected (ball x r ∩ S) := by
  have hx' : x ∈ ball x r ∩ S := ⟨mem_ball_self hr, hx⟩
  refine ⟨⟨x, hx'⟩, ?_⟩
  have aux : ∀ U W : Set V, IsOpen U → IsOpen W → ball x r ∩ S ⊆ U ∪ W →
      x ∈ U → ((ball x r ∩ S) ∩ W).Nonempty →
      ((ball x r ∩ S) ∩ (U ∩ W)).Nonempty := by
    rintro U W hU hW hw hxU ⟨y, hy, hyW⟩
    by_contra ha
    have hd : ∀ z ∈ ball x r ∩ S, z ∈ W → z ∉ U :=
      fun z hz hzW hzU => ha ⟨z, hz, hzU, hzW⟩
    have hK := ((isCompact_closedBall x (dist y x)).inter_right hS).inter_right hU.isClosed_compl
    obtain ⟨z, ⟨⟨hzy, hz⟩, hzU⟩, hm⟩ := hK.exists_isMinOn
      ⟨y, ⟨mem_closedBall.mpr le_rfl, hy.2⟩, hd y hy hyW⟩
      (continuous_id.dist continuous_const).continuousOn
    have hzr := lt_of_le_of_lt (mem_closedBall.mp hzy) (mem_ball.mp hy.1)
    have hzW := (hw ⟨mem_ball.mpr hzr, hz⟩).resolve_left hzU
    apply h z hz (fun he => hzU (he.symm ▸ hxU)) hzr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzW)] with t ht htW
    change dist z x ≤ dist t x
    by_cases hty : dist t x ≤ dist y x
    · exact (isMinOn_iff.mp hm) t ⟨⟨mem_closedBall.mpr hty, ht⟩,
        hd t ⟨mem_ball.mpr (hty.trans_lt (mem_ball.mp hy.1)), ht⟩ htW⟩
    · exact (mem_closedBall.mp hzy).trans (le_of_not_ge hty)
  intro U W hU hW hw hu hw'
  rcases hw hx' with hxU | hxW
  · exact aux U W hU hW hw hxU hw'
  · rw [inter_comm U W]
    exact aux W U hW hU (union_comm U W ▸ hw) hxW hu

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Orthogonality at a minimum, expressed as a one-sided length bound. -/
lemma norm_tangent_min {f : E → V} {p : E} {x : V} {D : E →L[ℝ] V}
    (hf : HasFDerivAt f D p) (hm : IsLocalMin (fun y => dist (f y) x) p)
    (u : E) (a b : ℝ) (ha : 0 ≤ a) :
    a * ‖f p - x‖ ≤ ‖a • (f p - x) + b • D u‖ := by
  have hsq : IsLocalMin (fun y => ‖f y - x‖ ^ 2) p := by
    change ∀ᶠ y in 𝓝 p, dist (f p) x ≤ dist (f y) x at hm
    filter_upwards [hm] with y hy
    rw [dist_eq_norm, dist_eq_norm] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy
  have hzero := DFunLike.congr_fun (hsq.hasFDerivAt_eq_zero (hf.sub_const x).norm_sq) u
  have hinner : ⟪f p - x, D u⟫ = 0 := by simpa [inner_sub_left] using hzero
  apply (sq_le_sq₀ (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _)).mp
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hinner,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  linarith [sq_nonneg ‖b • D u‖]

/-- Uniform quadratic error of chords relative to tangent spaces, with the
chord length itself (not the coordinate displacement) on the right. -/
lemma local_chord [FiniteDimensional ℝ E] {f : E → V} {p : E}
    (hf : ∀ᶠ u in 𝓝 p, ContDiffAt ℝ ∞ f u)
    (hi : Function.Injective (fderiv ℝ f p)) :
    ∃ s ∈ 𝓝 p, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ s, DifferentiableAt ℝ f a ∧
      ∀ b ∈ s, ‖f b - f a - fderiv ℝ f a (b-a)‖ ≤ C * ‖f b - f a‖ ^ 2 := by
  obtain ⟨K, hK, hL⟩ := (fderiv ℝ f p).injective_iff_antilipschitz.mp hi
  obtain ⟨s, hs, ha⟩ := (hf.self_of_nhds.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (c := K⁻¹ / 2) (Or.inr (half_pos (inv_pos.mpr hK)))
  let A := (K⁻¹ - K⁻¹ / 2)⁻¹
  have hA : AntilipschitzWith A (s.domRestrict f) := by
    convert! (hL.domRestrict s).add_lipschitzWith ha.lipschitz_sub
      (NNReal.half_lt_self (inv_ne_zero hK.ne'))
    simp [domRestrict]
  obtain ⟨L, t, ht, hT⟩ := (hf.self_of_nhds.fderiv_right (m := 1) (by
    change ((↑(1:ℕ∞):ℕ∞ω) + ↑(1:ℕ∞)) ≤ ↑(⊤:ℕ∞)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top)).exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (inter_mem ht hf))
  refine ⟨ball p r, ball_mem_nhds p hr, L * (A : ℝ)^2, by positivity, ?_⟩
  intro a ha'
  refine ⟨(show ContDiffAt ℝ ∞ f a from (hsub ha').2.2).differentiableAt (by simp), ?_⟩
  intro b hb'
  have hseg := (convex_ball p r).segment_subset ha' hb'
  have hB : ‖b - a‖ ≤ A * ‖f b - f a‖ := by
    simpa [Subtype.dist_eq, dist_eq_norm, domRestrict] using
      hA.le_mul_dist ⟨b, (hsub hb').1⟩ ⟨a, (hsub ha').1⟩
  have htaylor : ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ (L * ‖b - a‖) * ‖b - a‖ := by
    apply (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le' _ _
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    · exact fun u hu => (show ContDiffAt ℝ ∞ f u from (hsub (hseg hu)).2.2).differentiableAt (by simp)
    · intro u hu
      have hd := mem_closedBall.mp (segment_subset_closedBall_left a b hu)
      rw [dist_comm a b, dist_eq_norm, dist_eq_norm] at hd
      exact (hT.norm_sub_le (hsub (hseg hu)).2.1 (hsub ha').2.1).trans
        (mul_le_mul_of_nonneg_left hd (by positivity))
  refine htaylor.trans ?_
  calc
    _ = (L : ℝ) * ‖b - a‖ ^ 2 := by ring
    _ ≤ L * ((A : ℝ) * ‖f b - f a‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB 2) (by positivity)
    _ = _ := by ring

/-- Chords at z can be quadratically approximated by tangent vectors to S. -/
def Chord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set V) (z x : V) (C : ℝ) : Prop :=
  ∃ (f : E → V) (p u : E), f p = z ∧ (∀ t, f t ∈ S) ∧ DifferentiableAt ℝ f p ∧
    ‖x - z - fderiv ℝ f p u‖ ≤ C * ‖x-z‖ ^ 2

variable {M : Type*} [TopologicalSpace M]

lemma chord_on_ball [FiniteDimensional ℝ E] (w : M → V) (hw : IsEmbedding w)
    (hr : ∀ m, ∃ A : OpenPartialHomeomorph M E, m ∈ A.source ∧
      (∀ᶠ u in 𝓝 (A m), ContDiffAt ℝ ∞ (w ∘ A.symm) u) ∧
      Function.Injective (fderiv ℝ (w ∘ A.symm) (A m))) (m : M) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ z ∈ range w ∩ ball (w m) r, ∀ x ∈ range w ∩ ball (w m) r,
      Chord E (range w) z x C := by
  obtain ⟨A, hm, ha, hi⟩ := hr m
  obtain ⟨s, hs, C, hC, ht⟩ := local_chord ha hi
  have hU := inter_mem (A.open_source.mem_nhds hm) ((A.continuousAt hm).preimage_mem_nhds hs)
  rw [hw.isInducing.nhds_eq_comap] at hU
  obtain ⟨t, ht', hsub⟩ := mem_comap.mp hU
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.mp ht'
  refine ⟨r, C, hr', hC, ?_⟩
  rintro _ ⟨⟨u, rfl⟩, hu⟩ _ ⟨⟨v, rfl⟩, hv⟩
  obtain ⟨hu', hu''⟩ := @hsub u (hb hu)
  obtain ⟨hv', hv''⟩ := @hsub v (hb hv)
  refine ⟨w ∘ A.symm, A u, A v - A u, by simp [A.left_inv hu'],
    fun t => ⟨A.symm t, rfl⟩, (ht _ hu'').1, ?_⟩
  simpa only [Function.comp_apply, A.left_inv hu', A.left_inv hv'] using (ht _ hu'').2 _ hv''

/-- An envelope usable by a construction of functions with tiny derivatives. -/
lemma positive_envelope {V : Type*} [TopologicalSpace V] (P : V → ℝ → Prop)
    (hex : ∀ z, ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧ ∀ᶠ y in 𝓝 z, P y c) :
    ∃ b : V → ℝ, (∀ z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 z, c ≤ b x) ∧
      ∀ z, 0 < b z ∧ b z ≤ 1/2 ∧ P z (b z) := by
  let S (z : V) := {c : ℝ | 0 < c ∧ c ≤ 1/2 ∧ P z c}
  have hb : ∀ z, BddAbove (S z) := fun _ => ⟨1/2, fun _ hc => hc.2.1⟩
  have hpos (z : V) : 0 < sSup (S z) := by
    obtain ⟨c, hc, hc', hp⟩ := hex z
    exact hc.trans_le (le_csSup (hb z) ⟨hc, hc', hp.self_of_nhds⟩)
  have ha (z : V) : ∃ d ∈ S z, sSup (S z) / 2 < d := by
    obtain ⟨c, hc, hc', hp⟩ := hex z
    exact exists_lt_of_lt_csSup ⟨c, hc, hc', hp.self_of_nhds⟩ (half_lt_self (hpos z))
  choose b hb' hlarge using ha
  refine ⟨b, ?_, hb'⟩
  intro z
  obtain ⟨c, hc, hc', hp⟩ := hex z
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [hp] with x hx
  exact (div_le_div_of_nonneg_right (le_csSup (hb x) ⟨hc, hc', hx⟩) (by norm_num)).trans
    (hlarge x).le

def Budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set V) (z : V) (c : ℝ) : Prop :=
  z ∈ S → ∃ C : ℝ, 0 ≤ C ∧ 2*c*(1+‖z‖) < 1 ∧
    2*c*(C+(1+C)*‖z‖)*(1+‖z‖)^2 < 1 ∧
    ∀ x ∈ S, ‖x-z‖ < 2*c*(1+‖z‖) → Chord E S z x C

lemma exists_budget [FiniteDimensional ℝ E] (w : M → V) (hw : IsClosedEmbedding w)
    (hr : ∀ m, ∃ A : OpenPartialHomeomorph M E, m ∈ A.source ∧
      (∀ᶠ u in 𝓝 (A m), ContDiffAt ℝ ∞ (w ∘ A.symm) u) ∧
      Function.Injective (fderiv ℝ (w ∘ A.symm) (A m))) :
    ∃ b : V → ℝ, (∀ z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 z, c ≤ b x) ∧
      ∀ z, 0 < b z ∧ b z ≤ 1/2 ∧ Budget E (range w) z (b z) := by
  apply positive_envelope
  intro z
  by_cases hz : z ∈ range w
  · obtain ⟨m, rfl⟩ := hz
    obtain ⟨r, C, hr', hC, hc⟩ := chord_on_ball w hw.isEmbedding hr m
    have hsmall : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < 1/2 ∧
        2*c*(1+‖w m‖) < min 1 (r/2) ∧ 2*c*(C+(1+C)*‖w m‖)*(1+‖w m‖)^2 < 1 := by
      refine Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds ?_)
      have hcont : ContinuousAt (fun c : ℝ => 2*c*(1+‖w m‖)) 0 := by fun_prop
      have hcont' : ContinuousAt (fun c : ℝ => 2*c*(C+(1+C)*‖w m‖)*(1+‖w m‖)^2) 0 := by fun_prop
      exact (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num) : ∀ᶠ c : ℝ in 𝓝 0, c < 1/2).and
        ((hcont.eventually (gt_mem_nhds (by simpa using lt_min zero_lt_one (half_pos hr')))).and
        (hcont'.eventually (gt_mem_nhds (by simp))))
    obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := hsmall.exists
    refine ⟨c, hc₁, hc₂.le, ?_⟩
    have hcont : ContinuousAt (fun y : V => 2*c*(1+‖y‖)) (w m) := by fun_prop
    have hcont' : ContinuousAt (fun y : V => 2*c*(C+(1+C)*‖y‖)*(1+‖y‖)^2) (w m) := by fun_prop
    filter_upwards [ball_mem_nhds (w m) (half_pos hr'), hcont.eventually (gt_mem_nhds hc₃),
      hcont'.eventually (gt_mem_nhds hc₄)] with y hy hy₁ hy₂
    intro hyS
    obtain ⟨hy₁, hy₃⟩ := lt_min_iff.mp hy₁
    have hyd := mem_ball.mp hy
    refine ⟨C, hC, hy₁, hy₂, ?_⟩
    intro x hx hd
    apply hc y ⟨hyS, mem_ball.mpr (hyd.trans (half_lt_self hr'))⟩ x
    refine ⟨hx, mem_ball.mpr ((dist_triangle x y (w m)).trans_lt ?_)⟩
    rw [dist_eq_norm x y]
    exact (add_lt_add (hd.trans hy₃) hyd).trans_eq (add_halves r)
  · refine ⟨1/2, by norm_num, le_rfl, ?_⟩
    filter_upwards [hw.isClosed_range.isOpen_compl.mem_nhds hz] with z hz'
    exact fun h => (hz' h).elim

/-- The extra coordinate is 1 before rescaling. A short chord afterwards
is short in the original image, with a bound linear in the scale. -/
lemma projective_chord {x z ξ ζ : V} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hd' : d ≤ 1/2) (hx : a • ξ = x) (hz : d • ζ = z)
    (ℓ : V →L[ℝ] ℝ) (hℓ : ∀ v, |ℓ v| ≤ ‖v‖)
    (hx' : ℓ x = 1) (hz' : ℓ z = 1) (hD : ‖ζ-ξ‖ < 1) :
    a ≤ 2*d ∧ ‖x-z‖ ≤ a * (1+‖z‖) * ‖ζ-ξ‖ := by
  have ha' : a * ℓ ξ = 1 := by simpa [← hx] using hx'
  have hd'' : d * ℓ ζ = 1 := by simpa [← hz] using hz'
  have he : a * ℓ (ζ-ξ) * d = a - d := by
    rw [map_sub]
    linear_combination a * hd'' - d * ha'
  have hle : ℓ (ζ-ξ) ≤ 1 := (le_abs_self _).trans ((hℓ _).trans hD.le)
  constructor
  · have h : a * ℓ (ζ-ξ) * d ≤ a * 1 * (1/2) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle ha.le) hd.le).trans
        (mul_le_mul_of_nonneg_left hd' (by positivity))
    linarith
  · have hid : x-z = (a * ℓ (ζ-ξ)) • z - a • (ζ-ξ) := by
      rw [← hz, ← hx, smul_smul, he]
      module
    refine (congrArg norm hid).le.trans ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    calc
      _ ≤ a * ‖ζ-ξ‖ * ‖z‖ + a * ‖ζ-ξ‖ := by gcongr; apply hℓ
      _ = _ := by ring

lemma scalar_budget {a d c C R D Y Z : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hc : d ≤ c) (ha' : a ≤ 2*d)
    (hC : 0 ≤ C) (hY : 0 ≤ Y) (hZ : d*Y = Z)
    (hD : 0 < D) (hD' : D < 1) (hR : 0 ≤ R) (hR' : R ≤ a*(1+Z)*D)
    (hbudget : 2*c*(C+(1+C)*Z)*(1+Z)^2 < 1) :
    (C+c*(1+C)*Y)*R^2 < a*D := by
  have hc' := hd.trans_le hc
  have hZ' : 0 ≤ Z := hZ ▸ mul_nonneg hd.le hY
  have hA : (C+c*(1+C)*Y)*a ≤ 2*c*(C+(1+C)*Z) := by
    calc
      _ ≤ (C+c*(1+C)*Y)*(2*d) := by gcongr
      _ = 2*d*C + 2*c*(1+C)*Z := by rw [← hZ]; ring
      _ ≤ 2*c*C + 2*c*(1+C)*Z := by gcongr
      _ = _ := by ring
  have hB : (C+c*(1+C)*Y)*a*(1+Z)^2*D < 1 := by
    calc
      _ ≤ 2*c*(C+(1+C)*Z)*(1+Z)^2*1 := by gcongr
      _ < 1 := by simpa using hbudget
  calc
    _ ≤ (C+c*(1+C)*Y)*(a*(1+Z)*D)^2 := by gcongr
    _ = ((C+c*(1+C)*Y)*a*(1+Z)^2*D)*(a*D) := by ring
    _ < 1*(a*D) := by gcongr
    _ = _ := one_mul _

/-- Differentiate the identity f = (h ∘ f) • F instead of the quotient. -/
lemma projective_remainder {a d c C : ℝ} {x z ξ ζ v v' : V} {L : V →L[ℝ] ℝ}
    (hx : a • ξ = x) (hz : d • ζ = z) (hv : d • v' + (L v) • ζ = v)
    (hC : ‖x-z-v‖ ≤ C*‖x-z‖^2) (hc : ‖L‖ ≤ c)
    (ht : ‖a-d-L (x-z)‖ ≤ c*‖x-z‖^2) :
    ‖a • (ζ-ξ) + d • v'‖ ≤ (C + c*(1+C)*‖ζ‖) * ‖x-z‖^2 := by
  have hcn := (norm_nonneg L).trans hc
  have hL : ‖L (x-z-v)‖ ≤ c*(C*‖x-z‖^2) :=
    (L.le_opNorm _).trans (mul_le_mul hc hC (norm_nonneg _) hcn)
  have he : ‖a-d-L v‖ ≤ c*(1+C)*‖x-z‖^2 := by
    calc
      _ = ‖(a-d-L (x-z))+L (x-z-v)‖ := by rw [map_sub L (x-z) v]; congr 1; ring
      _ ≤ ‖a-d-L (x-z)‖ + ‖L (x-z-v)‖ := norm_add_le _ _
      _ ≤ c*‖x-z‖^2 + c*(C*‖x-z‖^2) := add_le_add ht hL
      _ = _ := by ring
  have hid : a • (ζ-ξ) + d • v' = (a-d-L v) • ζ - (x-z-v) := by
    rw [← hx, ← hz]
    calc
      _ = (a-d-L v) • ζ - (a • ξ-d • ζ-(d • v'+L v • ζ)) := by module
      _ = _ := by rw [hv]
  rw [hid]
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  calc
    _ ≤ c*(1+C)*‖x-z‖^2*‖ζ‖+C*‖x-z‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_right he (norm_nonneg _)) hC
    _ = _ := by ring

/-- A minimum on the image gives the opposite inequality to the
strict projective remainder bound. -/
lemma projective_min (h : V → ℝ) (hh : Differentiable ℝ h)
    (hp : ∀ z, 0 < h z) (S : Set V) (f : E → V) (hf : ∀ t, f t ∈ S)
    (p u : E) (hfp : DifferentiableAt ℝ f p)
    (P : V → V) (hP : ∀ z, P z = (h z)⁻¹ • z) (x : V)
    (hm : IsLocalMinOn (fun y => dist y (P x)) (P '' S) (P (f p))) :
    ∃ v' : V, h (f p) • v' + (fderiv ℝ h (f p) (fderiv ℝ f p u)) • P (f p) =
        fderiv ℝ f p u ∧
      h x * ‖P (f p)-P x‖ ≤ ‖h x • (P (f p)-P x) + h (f p) • v'‖ := by
  have hP' : DifferentiableAt ℝ (P ∘ f) p := by
    rw [show P = (fun z => (h z)⁻¹ • z) from funext hP]
    exact (((hh (f p)).comp p hfp).inv (hp _).ne').smul hfp
  have hderiv := (((hh (f p)).hasFDerivAt.comp p hfp.hasFDerivAt).smul hP'.hasFDerivAt)
  have hid : (h ∘ f) • (P ∘ f) = f := by
    funext y
    simp [hP, smul_inv_smul₀ (hp (f y)).ne']
  rw [hid] at hderiv
  refine ⟨fderiv ℝ (P ∘ f) p u, ?_, ?_⟩
  · exact DFunLike.congr_fun hderiv.fderiv.symm u
  · have hmap : Tendsto (P ∘ f) (𝓝 p) (𝓝[P '' S] (P (f p))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hP'.continuousAt.tendsto, Eventually.of_forall
        (fun y => ⟨f y, hf y, rfl⟩)⟩
    have hmin : IsLocalMin (fun y => dist ((P ∘ f) y) (P x)) p := hmap.eventually hm
    exact norm_tangent_min hP'.hasFDerivAt hmin u (h x) (h (f p)) (hp _).le

/-- No point at a positive distance less than one from the center can be
a local minimum of distance on the rescaled image. -/
lemma no_projective_min {S : Set V} {z x : V} {c : ℝ} (hz : z ∈ S) (hx : x ∈ S)
    (hbud : Budget E S z c) (hc : c ≤ 1/2) (ℓ : V →L[ℝ] ℝ)
    (hℓ : ∀ v, |ℓ v| ≤ ‖v‖) (hx' : ℓ x = 1) (hz' : ℓ z = 1)
    (h : V → ℝ) (hh : Differentiable ℝ h) (hp : ∀ z, 0 < h z)
    (hj : h z ≤ c ∧ ‖fderiv ℝ h z‖ ≤ c ∧
      ∀ t, ‖t-z‖ < 1 → ‖h t - h z - fderiv ℝ h z (t-z)‖ ≤ c * ‖t-z‖ ^ 2)
    (P : V → V) (hP : ∀ v, P v = (h v)⁻¹ • v)
    (hne : P z ≠ P x) (hD : dist (P z) (P x) < 1) :
    ¬ IsLocalMinOn (fun y => dist y (P x)) (P '' S) (P z) := by
  intro hm
  obtain ⟨C, hC, hR, hbudget, hch⟩ := hbud hz
  have hid : ∀ y, h y • P y = y := fun y => by rw [hP, smul_inv_smul₀ (hp y).ne']
  rw [dist_eq_norm] at hD
  obtain ⟨ha, hdist⟩ := projective_chord (hp x) (hp z) (hj.1.trans hc)
    (hid x) (hid z) ℓ hℓ hx' hz' hD
  have ht : ‖x-z‖ < 2*c*(1+‖z‖) := by
    refine hdist.trans_lt ((mul_lt_of_lt_one_right (mul_pos (hp x) (by positivity)) hD).trans_le ?_)
    exact mul_le_mul_of_nonneg_right (ha.trans (by gcongr; exact hj.1)) (by positivity)
  obtain ⟨f, p, u, hf, hfs, hfp, htang⟩ := hch x hx ht
  obtain ⟨v', hv', hmin⟩ := projective_min h hh hp S f hfs p u hfp P hP x (hf.symm ▸ hm)
  rw [hf] at hv' hmin
  have hrem := projective_remainder (hid x) (hid z) hv' htang hj.2.1 (hj.2.2 x (ht.trans hR))
  have heq : h z * ‖P z‖ = ‖z‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (hp z)] using congrArg norm (hid z)
  exact (not_lt_of_ge (hmin.trans hrem)) (scalar_budget (hp x) (hp z) hj.1 ha hC
    (norm_nonneg _) heq (norm_sub_pos_iff.mpr hne) hD (norm_nonneg _) hdist hbudget)

/-- Given a closed immersion with a constant coordinate, rescale by a
smooth positive factor to obtain the uniform small-ball property. -/
theorem exists_rescaling {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] (w : M → V)
    (hw : IsClosedEmbedding w) (ℓ : V →L[ℝ] ℝ) (hℓ : ∀ x, ℓ (w x) = 1)
    (hb : ∀ v, |ℓ v| ≤ ‖v‖)
    (hr : ∀ m, ∃ A : OpenPartialHomeomorph M E, m ∈ A.source ∧
      (∀ᶠ u in 𝓝 (A m), ContDiffAt ℝ ∞ (w ∘ A.symm) u) ∧
      Function.Injective (fderiv ℝ (w ∘ A.symm) (A m))) :
    ∃ h : V → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, 0 < h z) ∧ (∀ z, h z ≤ 1) ∧
      (let F := fun m => (h (w m))⁻¹ • w m
       IsClosed (range F) → ∀ x ∈ range F, ∀ δ : ℝ, 0 < δ → δ < 1 →
         IsConnected (ball x δ ∩ range F)) := by
  obtain ⟨b, hb', hbud⟩ := exists_budget w hw hr
  obtain ⟨h, hs, hp, hj⟩ := MO131802.tiny_smooth b hb'
  have hhalf (z : V) := (hbud z).2.1
  refine ⟨h, hs, hp, fun z => (hj z).1.trans ((hhalf z).trans (by norm_num)), ?_⟩
  let P (v : V) := (h v)⁻¹ • v
  change IsClosed (range (P ∘ w)) → ∀ x ∈ range (P ∘ w), ∀ δ : ℝ,
    0 < δ → δ < 1 → IsConnected (ball x δ ∩ range (P ∘ w))
  rw [range_comp]
  rintro hclosed _ ⟨_, ⟨m, rfl⟩, rfl⟩ δ hδ hδ'
  apply connected_ball_of_no_other_min hclosed ⟨w m, mem_range_self m, rfl⟩ hδ
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ hne hdist
  exact no_projective_min (mem_range_self n) (mem_range_self m) (hbud (w n)).2.2
    (hhalf _) ℓ hb (hℓ m) (hℓ n) h (hs.differentiable (by simp)) hp (hj _)
    P (fun _ => rfl) hne (hdist.trans hδ')

end MO131802.Balls



open scoped ContDiff Manifold
namespace MO131802

/-- In fact neither noncompactness nor finitely generated cohomology is needed. -/
theorem uniform_small_ball_embedding {n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EE n) M] [IsManifold (𝓘(ℝ, EE n)) ∞ M] :
    ∃ (N : ℕ) (ε : ℝ) (f : M → EE N), 0 < ε ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ, EE n)) (𝓘(ℝ, EE N)) ∞ f ∧
      IsClosed (Set.range f) ∧
      ∀ x ∈ Set.range f, ∀ δ : ℝ, 0 < δ → δ < ε →
        IsConnected (Metric.ball x δ ∩ Set.range f) := by
  obtain ⟨w, ℓ, hwe, hws, hℓ, hnorm, hcharts⟩ :=
    exists_homogeneous_embedding (M := M) (n := n)
  have hcharts₁ (x : M) : ∃ A : OpenPartialHomeomorph M (EE n), x ∈ A.source ∧
      (∀ᶠ u in 𝓝 (A x), ContDiffAt ℝ ∞ (w ∘ A.symm) u) ∧
      Function.Injective (fderiv ℝ (w ∘ A.symm) (A x)) := by
    obtain ⟨A, hx, _, hua, hinj⟩ := hcharts x
    exact ⟨A, hx, hua, hinj⟩
  have hcharts₂ (x : M) : ∃ A : OpenPartialHomeomorph M (EE n), x ∈ A.source ∧
      A ∈ IsManifold.maximalAtlas (𝓘(ℝ, EE n)) ∞ M ∧
      Function.Injective (fderiv ℝ (w ∘ A.symm) (A x)) := by
    obtain ⟨A, hx, hA, _, hinj⟩ := hcharts x
    exact ⟨A, hx, hA, hinj⟩
  obtain ⟨h, hsm, hp, hle, hball⟩ :=
    Balls.exists_rescaling w hwe ℓ hℓ hnorm hcharts₁
  obtain ⟨hclosed, hemb⟩ :=
    projective_embedding w ℓ h hwe.isClosed_range hwe.isEmbedding hws hcharts₂ hℓ hsm hp hle
  exact ⟨2*n+3, 1, fun x => (h (w x))⁻¹ • w x, zero_lt_one, hemb, hclosed, hball hclosed⟩

end MO131802


theorem OMA.solution : type_of% @OMA.S_mo_131802.main := by
  intro n M _ _ _ _ _ _ _
  exact MO131802.uniform_small_ball_embedding (n := n) (M := M)
