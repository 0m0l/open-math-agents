import OMAStatements.S_mo_309734
import Mathlib

/-!
# Reduction of mo-309734 (non-cuspy triangulations of smooth manifolds)

This follows Whitney's route to Whitehead's triangulation theorem (J. H. C. Whitehead, *On C^1-complexes*,
Ann. of Math. 41 (1940); H. Whitney, *Geometric Integration Theory*, Ch. IV; J. Munkres, *Elementary Differential
Topology*, Ch. II). The two hypotheses are:

* `H1`: a closed submanifold of `ℝ^N` is a smooth retract of an open neighbourhood;
* `H2`: near a closed submanifold there is a locally finite polyhedron which the retraction maps homeomorphically
  onto the submanifold, immersing each closed `n`-simplex. This is the core of the theorem.

What is proved here: the closed Whitney embedding of a (possibly noncompact) manifold in some `ℝ^N` (adapted from an
accepted proof, credited below), the inverse function theorem on a neighbourhood of a compact set (so an injective immersion of a
closed simplex extends to a diffeomorphism between open sets), the homeomorphism between the abstract realization of
the statement (weak topology) and a locally finite geometric polyhedron, the extension from top simplices to all
faces and all vertex enumerations, the empty manifold, and the passage from `Type u` to `Type`.
-/

-- Credit: @nlhoahiep

namespace OMA.R_mo_309734_R1

open scoped Manifold ContDiff Topology
open Set Function OMA.S_mo_309734

universe u

/-- **Smooth neighbourhood retraction.** A nonempty closed submanifold of `ℝ^N` is a smooth retract
of an open neighbourhood (a consequence of the tubular neighbourhood theorem). -/
def H1 : Prop :=
  ∀ (n N : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [Nonempty M]
    (i : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 n) (𝓡 N) ∞ i →
    Topology.IsClosedEmbedding i → (∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 N) i x)) →
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M),
      IsOpen U ∧ Set.range i ⊆ U ∧ ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U ∧ ∀ x, r (i x) = x

/-- **Polyhedral approximation.** Let `r : U → M` be a smooth retraction of an open neighbourhood
of a closed submanifold `M ⊆ ℝ^N`. Then `U` contains a locally finite geometric simplicial complex
`K`, all of whose simplices are faces of `n`-simplices, such that `r` maps the polyhedron `|K|`
homeomorphically onto `M` and is an immersion on each closed `n`-simplex. -/
def H2 : Prop :=
  ∀ (n N : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (i : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 n) (𝓡 N) ∞ i →
    Topology.IsClosedEmbedding i → (∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 N) i x)) →
    ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M),
      IsOpen U → Set.range i ⊆ U → ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U → (∀ x, r (i x) = x) →
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)), K.space ⊆ U ∧
      (∀ x ∈ K.space, ∃ O ∈ nhds x, {s ∈ K.faces |
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
      (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1) ∧
      (∃ h : K.space ≃ₜ M, ∀ x, h x = r x) ∧
      ∀ t ∈ K.faces, t.card = n + 1 →
        ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
        ∀ v ∈ vectorSpan ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
          mfderiv (𝓡 N) (𝓡 n) r x v = 0 → v = 0

/-! ### Whitney embedding -/

section WhitneyEmbedding

-- The declarations of this section, except the last, are taken from the accepted proof of mo-131802 (its helper
-- definition `scalarProbe` is turned into the existence statement `exists_probes`); the last one adapts its
-- `exists_homogeneous_embedding`.
-- Credit: @brunopjacob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-131802.lean (via LTS Wiki)

open Filter MeasureTheory IsManifold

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- Countably many smooth scalar functions, built from a bump covering, which separate points and
tangent vectors. -/
theorem exists_probes {ι : Type*} (b : SmoothBumpCovering ι (𝓡 n) M) :
    ∃ sp : ι × Option (Fin n) → M → ℝ,
      (∀ i, ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (sp i)) ∧
      (∀ i, support (sp i) ⊆ support (b i.1)) ∧
      (∀ x y : M, x ≠ y → ∃ i, sp i x ≠ sp i y) ∧
      (∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
        ∃ i, mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (sp i) x v ≠ 0) := by
  obtain ⟨sp, hnone, hsome⟩ : ∃ sp : ι × Option (Fin n) → M → ℝ,
      (∀ i, sp (i, none) = b i) ∧ (∀ i k, sp (i, some k) = fun x =>
        EuclideanSpace.proj (𝕜 := ℝ) k (b i x • extChartAt (𝓡 n) (b.c i) x)) :=
    ⟨fun i x => match i.2 with
      | none => b i.1 x
      | some k => EuclideanSpace.proj (𝕜 := ℝ) k (b i.1 x • extChartAt (𝓡 n) (b.c i.1) x),
      fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨sp, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k⟩
    cases k with
    | none => rw [hnone]; exact (b i).contMDiff
    | some k =>
      rw [hsome]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp
        ((b i).contMDiff_smul contMDiffOn_extChartAt)
  · rintro ⟨i, k⟩ x hx
    by_contra h
    have hz : b i x = 0 := by simpa only [mem_support, not_not] using h
    cases k <;> simp [hnone, hsome, hz] at hx
  · intro x y hne
    by_contra! h
    let i := b.ind x (mem_univ x)
    have eₓ : b i x = 1 := b.apply_ind x (mem_univ x)
    have e_y : b i y = 1 := by
      have := h (i, none)
      rw [hnone] at this
      exact this.symm.trans eₓ
    have hxy : extChartAt (𝓡 n) (b.c i) x = extChartAt (𝓡 n) (b.c i) y := by
      ext k
      have e := h (i, some k)
      simpa only [hsome, eₓ, e_y, one_smul, EuclideanSpace.coe_proj] using e
    exact hne ((extChartAt (𝓡 n) (b.c i)).injOn
      (b.mem_extChartAt_source_of_eq_one eₓ) (b.mem_extChartAt_source_of_eq_one e_y) hxy)
  · intro x v hv
    by_contra! h
    let i := b.ind x (mem_univ x)
    have eₓ : b i x = 1 := b.apply_ind x (mem_univ x)
    have hsrc : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)).source :=
      b.mem_chartAt_source_of_eq_one eₓ
    have hzero : (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)) x) v = 0 := by
      change (show EuclideanSpace ℝ (Fin n) from (mfderiv (𝓡 n) (𝓡 n)
        (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)) x) v) = (0 : EuclideanSpace ℝ (Fin n))
      ext k
      have he : sp (i, some k) =ᶠ[𝓝 x]
          (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)) := by
        refine (b.eventuallyEq_one x (mem_univ x)).mono fun y hy => ?_
        have hy' : b i y = 1 := hy
        simp only [hsome, hy', one_smul, Function.comp_apply]
        rfl
      have hk := h (i, some k)
      rw [he.mfderiv_eq, mfderiv_comp _
        (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.mdifferentiableAt
        ((mdifferentiable_chart (b.c i)).mdifferentiableAt hsrc),
        ContinuousLinearMap.mfderiv_eq] at hk
      exact hk
    exact hv ((mdifferentiable_chart (b.c i)).mfderiv_injective hsrc
      (hzero.trans ((mfderiv (𝓡 n) (𝓡 n)
        (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)) x).map_zero).symm))

variable [SecondCountableTopology M]

/-- Weak Whitney embedding input: a smooth injective immersion into
real dimension 2n+1, before requiring properness. -/
theorem exists_injective_immersion_euclidean :
    ∃ g : M → EuclideanSpace ℝ (Fin (2*n+1)), ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n+1)))) ∞ g ∧ Function.Injective g ∧
      ∀ x : M, Function.Injective (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n+1)))) g x) := by
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨ι, b, -⟩ := SmoothBumpCovering.exists_isSubordinate I (s := (Set.univ : Set M))
    (U := fun _ => Set.univ) isClosed_univ (fun _ _ => univ_mem)
  letI := b.locallyFinite.encodable fun i => (b i).nonempty_support
  obtain ⟨sp, sp_smooth, sp_support, sp_separates, sp_tangent⟩ := exists_probes b
  let U (i : ι) := (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)).target
  let ψ (i : ι) : EuclideanSpace ℝ (Fin n) → M := (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)).symm
  let φ (j : ℕ) : M → ℝ :=
    match Encodable.decode₂ (ι × Option (Fin n)) j with
    | none => fun _ => 0
    | some q => sp q
  have φ_enc (q : ι × Option (Fin n)) : φ (Encodable.encode q) = sp q := by
    simp [φ, Encodable.decode₂_encode]
  have hsm (j : ℕ) : ContMDiff I (𝓘(ℝ, ℝ)) ∞ (φ j) := by
    unfold φ
    split
    · exact contMDiff_const
    · exact sp_smooth _
  have cover (x : M) : ∃ i p, p ∈ U i ∧ ψ i p = x := by
    let i := b.ind x (mem_univ x)
    have hs := b.mem_chartAt_ind_source x (mem_univ x)
    exact ⟨i, chartAt (EuclideanSpace ℝ (Fin n)) (b.c i) x, (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)).map_source hs,
      (chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)).left_inv hs⟩
  have hc (i : ι) (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U i) : ContMDiffAt I I ∞ (ψ i) p :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (b.c i)) hp
  have hf (i : ι) (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U i) : ContinuousAt (ψ i) p :=
    (hc i p hp).continuousAt
  have hφ (j : ℕ) (i : ι) (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U i) :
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
      refine ⟨q, ⟨⟨y, sp_support q ?_, hyt⟩, trivial⟩,
        Encodable.decode₂_eq_some.mp he⟩
      simpa only [φ, he] using hy
  have hsep (x y : M) (h : x ≠ y) : ∃ j, φ j x ≠ φ j y := by
    obtain ⟨q,hq⟩ := sp_separates x y h
    exact ⟨Encodable.encode q, by rwa [φ_enc]⟩
  have DJ (i : ι) (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U i) :
      Function.Bijective (mfderiv I I (ψ i) p) :=
    (mdifferentiable_chart (b.c i)).symm.mfderiv_bijective hp
  have htan (i : ι) (p v : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U i) (hv : v ≠ 0) :
      ∃ j, fderiv ℝ (φ j ∘ ψ i) p v ≠ 0 := by
    have hv' : (mfderiv I I (ψ i) p) v ≠ 0 := fun e =>
      hv ((DJ i p hp).injective (e.trans ((mfderiv I I (ψ i) p).map_zero).symm))
    obtain ⟨q,hq⟩ := sp_tangent (ψ i p) _ hv'
    use Encodable.encode q
    have hG : MDifferentiableAt I (𝓘(ℝ, ℝ)) (sp q) (ψ i p) :=
      (sp_smooth q).mdifferentiableAt (by simp)
    have hψ : MDifferentiableAt I I (ψ i) p := (hc i p hp).mdifferentiableAt (by simp)
    rw [φ_enc, ← mfderiv_eq_fderiv, mfderiv_comp _ hG hψ]
    exact hq
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) < Module.finrank ℝ (EuclideanSpace ℝ (Fin (2*n+1))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega
  obtain ⟨g, hg, hs, hd⟩ := embed_from_probes U ψ cover hf φ hφ hl hsep htan hdim
  have hh (x : M) : ContMDiffAt I (𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n+1)))) ∞ g x := by
    obtain ⟨i, p, hp, rfl⟩ := cover x
    let e := chartAt (EuclideanSpace ℝ (Fin n)) (b.c i)
    have hx : ψ i p ∈ e.source := e.map_target hp
    have hp' : e (ψ i p) = p := e.right_inv hp
    have hchart : ContMDiffAt I I ∞ e (ψ i p) :=
      (contMDiffOn_chart (x := b.c i)).contMDiffAt (e.open_source.mem_nhds hx)
    have hj : ContMDiffAt I (𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n+1)))) ∞ (g ∘ ψ i) (e (ψ i p)) :=
      hp'.symm ▸ (hs i p hp).contMDiffAt
    apply (hj.comp _ hchart).congr_of_eventuallyEq
    exact Filter.mem_of_superset (e.open_source.mem_nhds hx) fun y hy => congrArg g (e.left_inv hy).symm
  refine ⟨g, hh, hg, fun x => ?_⟩
  obtain ⟨i,p,hp,rfl⟩ := cover x
  have h_comp := hd i p hp
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ ((hh (ψ i p)).mdifferentiableAt (by simp))
    ((hc i p hp).mdifferentiableAt (by simp))] at h_comp
  exact (Function.Injective.of_comp_iff' _ (DJ i p hp)).mp h_comp

/-- Every second-countable finite-dimensional smooth manifold admits a smooth
scalar function with compact sublevel sets. -/
theorem exists_smooth_proper_exhaustion :
    ∃ h : M → ℝ, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, ℝ)) ∞ h ∧ ∀ R : ℝ, IsCompact (h ⁻¹' Iic R) := by
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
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

/-- **Whitney embedding.** Every smooth manifold (Hausdorff, second countable, not necessarily
compact) has a smooth immersion into some `ℝ^N` that is a closed embedding. -/
theorem exists_closed_embedding :
    ∃ (N : ℕ) (i : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 n) (𝓡 N) ∞ i ∧
      Topology.IsClosedEmbedding i ∧ ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 N) i x) := by
  let V₀ := EuclideanSpace ℝ (Fin (2*n+1))
  let P : (V₀ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2*n+2)) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [V₀, Module.finrank_prod])
  obtain ⟨g, hg, hgi, hgd⟩ := exists_injective_immersion_euclidean (M := M) (n := n)
  obtain ⟨h, hh, hhc⟩ := exists_smooth_proper_exhaustion (M := M) (n := n)
  let B : M → V₀ × ℝ := fun x => (g x, h x)
  let w : M → EuclideanSpace ℝ (Fin (2*n+2)) := P ∘ B
  have hb : ContMDiff (𝓡 n) (𝓘(ℝ, V₀ × ℝ)) ∞ B := hg.prodMk_space hh
  have hw : ContMDiff (𝓡 n) (𝓡 (2*n+2)) ∞ w := P.contDiff.contMDiff.comp hb
  have hproper : IsProperMap h := isProperMap_iff_isCompact_preimage.mpr
    ⟨hh.continuous, fun {K} hK => by
      obtain ⟨R, hR⟩ := hK.bddAbove
      exact (hhc R).of_isClosed_subset (hK.isClosed.preimage hh.continuous)
        (fun x hx => hR hx)⟩
  have hbproper : IsProperMap B := isProperMap_of_comp_of_t2 hb.continuous continuous_snd hproper
  have hwproper : IsProperMap w := P.toHomeomorph.isProperMap.comp hbproper
  have hwi : Injective w := P.injective.comp (fun x y e => hgi (congrArg Prod.fst e))
  refine ⟨2*n+2, w, hw, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hw.continuous hwi hwproper.isClosedMap, fun x => ?_⟩
  have hbd : Injective (mfderiv (𝓡 n) (𝓘(ℝ, V₀ × ℝ)) B x) := by
    let fst := ContinuousLinearMap.fst ℝ V₀ ℝ
    have hPg : mfderiv (𝓡 n) (𝓘(ℝ, V₀)) g x
        = fst.comp (mfderiv (𝓡 n) (𝓘(ℝ, V₀ × ℝ)) B x) := by
      change mfderiv (𝓡 n) (𝓘(ℝ, V₀)) (fst ∘ B) x = _
      rw [mfderiv_comp _ fst.differentiableAt.mdifferentiableAt (hb.mdifferentiableAt (by simp)),
        ContinuousLinearMap.mfderiv_eq] <;> rfl
    intro a d e
    apply hgd x
    rw [hPg]
    exact congrArg fst e
  change Injective (mfderiv (𝓡 n) (𝓡 (2*n+2)) (P ∘ B) x)
  rw [mfderiv_comp _ P.differentiableAt.mdifferentiableAt
    (hb.mdifferentiableAt (by simp)), P.mfderiv_eq]
  exact P.injective.comp hbd

end WhitneyEmbedding

/-! ### From a polyhedron to a triangulation -/

/-- Inverse function theorem on a manifold: smooth with injective derivative between
manifolds of the same dimension gives a local diffeomorphism. -/
theorem localDiffeo {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : EuclideanSpace ℝ (Fin n) → M) (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (hg : ContMDiffOn (𝓡 n) (𝓡 n) ∞ g O) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ O)
    (hd : Injective (mfderiv (𝓡 n) (𝓡 n) g x)) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g x := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) (g x) with hc
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c c.source := contMDiffOn_chart
  have hct : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hgx : g x ∈ c.source := mem_chart_source _ _
  set S0 := O ∩ g ⁻¹' c.source with hS0
  have hS0o : IsOpen S0 := hg.continuousOn.isOpen_inter_preimage hO c.open_source
  have hxS0 : x ∈ S0 := ⟨hx, hgx⟩
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => c (g z) with hf
  have hfs : ContDiffOn ℝ ∞ f S0 := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hcs.comp (hg.mono inter_subset_left) (fun z hz => hz.2)
  have hfa : ∀ z ∈ S0, ContDiffAt ℝ ∞ f z := fun z hz => hfs.contDiffAt (hS0o.mem_nhds hz)
  have hinj : Injective (fderiv ℝ f x) := by
    have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) g x :=
      (hg.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) c (g x) :=
      (hcs.contMDiffAt (c.open_source.mem_nhds hgx)).mdifferentiableAt (by simp)
    have h3 : mfderiv (𝓡 n) (𝓡 n) f x
        = (mfderiv (𝓡 n) (𝓡 n) c (g x)).comp (mfderiv (𝓡 n) (𝓡 n) g x) :=
      mfderiv_comp x h2 h1
    have h4 : (mfderiv (𝓡 n) (𝓡 n) c (g x)).IsInvertible := by
      have := isInvertible_mfderiv_extChartAt (I := 𝓡 n) (x := g x) (y := g x)
        (mem_extChartAt_source _)
      simpa [extChartAt, hc] using! this
    rw [← mfderiv_eq_fderiv, h3]
    exact h4.injective.comp hd
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ f x :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f x : _ →ₗ[ℝ] _) hinj).toContinuousLinearEquiv, by
      ext v; rfl⟩
  have hfd : HasFDerivAt f (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
    rw [hA]; exact ((hfa x hxS0).differentiableAt (by simp)).hasFDerivAt
  set P := (hfa x hxS0).toOpenPartialHomeomorph f hfd (by simp) with hP
  have hPf : ∀ z, P z = f z := fun z => rfl
  have hxP : x ∈ P.source := (hfa x hxS0).mem_toOpenPartialHomeomorph_source hfd (by simp)
  set R : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    range ((↑) : (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) → _) with hR
  have hRo : IsOpen R := ContinuousLinearEquiv.isOpen
  set S1 := P.source ∩ (S0 ∩ fderiv ℝ f ⁻¹' R) with hS1
  have hS1o : IsOpen S1 := P.open_source.inter
    ((hfs.continuousOn_fderiv_of_isOpen hS0o (by simp)).isOpen_inter_preimage hS0o hRo)
  have hxS1 : x ∈ S1 := ⟨hxP, hxS0, A, hA⟩
  set T0 := P.target ∩ P.symm ⁻¹' S1 with hT0
  have hT0o : IsOpen T0 := P.isOpen_inter_preimage_symm hS1o
  set T := c.source ∩ c ⁻¹' T0 with hT
  have hTo : IsOpen T := c.isOpen_inter_preimage hT0o
  have hsymm : ContDiffOn ℝ ∞ P.symm T0 := by
    intro y hy
    obtain ⟨B, hB⟩ := hy.2.2.2
    refine (P.contDiffAt_symm (f₀' := B) hy.1 ?_ (hfa _ hy.2.2.1)).contDiffWithinAt
    rw [hB]
    exact ((hfa _ hy.2.2.1).differentiableAt (by simp)).hasFDerivAt
  refine ⟨{ toFun := g
            invFun := fun y => P.symm (c y)
            source := S1
            target := T
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := hS1o
            open_target := hTo
            contMDiffOn_toFun := hg.mono (fun z hz => hz.2.1.1)
            contMDiffOn_invFun := ?_ }, hxS1, fun z _ => rfl⟩
  · intro z hz
    refine ⟨hz.2.1.2, P.map_source hz.1, ?_⟩
    show P.symm (P z) ∈ S1
    rw [P.left_inv hz.1]; exact hz
  · intro y hy; exact hy.2.2
  · intro z hz; exact P.left_inv hz.1
  · intro y hy
    have h1 : f (P.symm (c y)) = c y := P.right_inv hy.2.1
    exact c.injOn hy.2.2.2.1.2 hy.1 h1
  · exact (contMDiffOn_iff_contDiffOn.2 hsymm).comp (hcs.mono inter_subset_left) (fun y hy => hy.2)

/-- A smooth map that is injective on a compact set, with injective derivative there, restricts to a
diffeomorphism from an open neighbourhood of that set onto an open set. -/
theorem exists_diffeo {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : EuclideanSpace ℝ (Fin n) → M) (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (hg : ContMDiffOn (𝓡 n) (𝓡 n) ∞ g O) (C : Set (EuclideanSpace ℝ (Fin n)))
    (hC : IsCompact C) (hCO : C ⊆ O) (hinj : InjOn g C)
    (hd : ∀ x ∈ C, Injective (mfderiv (𝓡 n) (𝓡 n) g x)) :
    ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (V : TopologicalSpace.Opens M)
      (_ : C ⊆ (U : Set (EuclideanSpace ℝ (Fin n)))) (Φ : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V),
      ∀ x : U, (Φ x).1 = g x := by
  have hloc := fun x (hx : x ∈ C) => localDiffeo g O hO hg x (hCO hx) (hd x hx)
  have : Nonempty (PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞) :=
    ⟨{ toFun := g, invFun := fun _ => 0, source := ∅, target := ∅
       map_source' := fun _ h => h.elim, map_target' := fun _ h => h.elim
       left_inv' := fun _ h => h.elim, right_inv' := fun _ h => h.elim
       open_source := isOpen_empty, open_target := isOpen_empty
       contMDiffOn_toFun := fun _ h => h.elim, contMDiffOn_invFun := fun _ h => h.elim }⟩
  choose! P hPx hPg using hloc
  have hPg' : ∀ x ∈ C, ∀ z ∈ (P x).source, (P x).toPartialEquiv z = g z :=
    fun x hx z hz => (hPg x hx hz).symm
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hC
    (fun x hx => (hg.continuousOn.continuousAt (hO.mem_nhds (hCO hx))))
    (fun x hx => ⟨(P x).source, (P x).open_source.mem_nhds (hPx x hx), fun a ha b hb hab =>
      (P x).toPartialEquiv.injOn ha hb (by rw [hPg' x hx a ha, hPg' x hx b hb, hab])⟩)
  obtain ⟨t', ht'o, hCt', ht't⟩ := mem_nhdsSet_iff_exists.1 ht
  set U : Set (EuclideanSpace ℝ (Fin n)) := (t' ∩ O) ∩ ⋃ x ∈ C, (P x).source with hU
  have hUo : IsOpen U := (ht'o.inter hO).inter
    (isOpen_biUnion fun x _ => (P x).open_source)
  have hCU : C ⊆ U := fun x hx => ⟨⟨hCt' hx, hCO hx⟩, mem_biUnion hx (hPx x hx)⟩
  have hUinj : InjOn g U := htinj.mono fun x hx => ht't hx.1.1
  -- the local inverses
  have key : ∀ z ∈ U, ∃ x ∈ C, z ∈ (P x).source := fun z hz => by
    simpa using hz.2
  have hopen : ∀ x ∈ C, IsOpen ((P x).target ∩ (P x).invFun ⁻¹' U) := fun x _ =>
    (P x).contMDiffOn_invFun.continuousOn.isOpen_inter_preimage (P x).open_target hUo
  have hsub : ∀ x ∈ C, ∀ y ∈ (P x).target ∩ (P x).invFun ⁻¹' U, g ((P x).invFun y) = y := by
    intro x hx y hy
    exact (hPg' x hx _ ((P x).map_target hy.1)).symm.trans ((P x).right_inv hy.1)
  have hmem : ∀ x ∈ C, ∀ z ∈ U, z ∈ (P x).source →
      g z ∈ (P x).target ∩ (P x).invFun ⁻¹' U := by
    intro x hx z hz hzs
    rw [← hPg' x hx z hzs]
    refine ⟨(P x).map_source hzs, ?_⟩
    show (P x).toPartialEquiv.symm _ ∈ U
    rw [(P x).left_inv hzs]; exact hz
  have hVo : IsOpen (g '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hzs⟩ := key z hz
    exact Filter.mem_of_superset ((hopen x hx).mem_nhds (hmem x hx z hz hzs))
      fun y hy => ⟨_, hy.2, hsub x hx y hy⟩
  let e : U ≃ (g '' U : Set M) := hUinj.bijOn_image.equiv g
  have he : ∀ z : U, (e z).1 = g z.1 := fun z => rfl
  let U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨U, hUo⟩
  let V' : TopologicalSpace.Opens M := ⟨g '' U, hVo⟩
  let e' : U' ≃ V' := e
  have he' : ∀ z : U', (e' z).1 = g z.1 := fun z => rfl
  refine ⟨U', V', hCU, { toEquiv := e', contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, he'⟩
  · rw [← ContMDiff.subtypeVal_comp_iff]
    exact (hg.mono (fun z hz => hz.1.2 : U ⊆ O)).comp_contMDiff contMDiff_subtype_val
      (fun z => z.2)
  · rw [← ContMDiff.subtypeVal_comp_iff]
    intro y
    obtain ⟨z, rfl⟩ := e'.surjective y
    obtain ⟨x, hx, hzs⟩ := key z.1 z.2
    have hm := hmem x hx z.1 z.2 hzs
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (P x).invFun (g z.1) :=
      (P x).contMDiffOn_invFun.contMDiffAt ((P x).open_target.mem_nhds hm.1)
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun y : V' => (P x).invFun y.1) (e' z) :=
      ContMDiffAt.comp (e' z) h1 contMDiff_subtype_val.contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ y : V' in 𝓝 (e' z), y.1 ∈ (P x).target ∩ (P x).invFun ⁻¹' U :=
      continuous_subtype_val.continuousAt.eventually ((hopen x hx).mem_nhds hm)
    filter_upwards [h3] with y hy
    apply hUinj (e'.symm y).2 hy.2
    rw [hsub x hx y.1 hy, ← he', Equiv.apply_symm_apply]

/-- Affine combinations over an affinely independent finite set have unique weights. -/
theorem weights_unique {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) (f g : E → ℝ)
    (h1 : ∑ v ∈ s, f v = ∑ v ∈ s, g v) (h2 : ∑ v ∈ s, f v • v = ∑ v ∈ s, g v • v) :
    ∀ v ∈ s, f v = g v := by
  intro v hv
  have := affineIndependent_iff.1 hs Finset.univ (fun v : s => f v - g v)
    (by rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s f, Finset.sum_coe_sort s g, h1, sub_self])
    (by
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s (fun v => f v • v),
        Finset.sum_coe_sort s (fun v => g v • v), h2, sub_self])
    ⟨v, hv⟩ (Finset.mem_univ _)
  linarith

theorem faceMap_support {V : Type*} (A : AbstractSimplicialComplex V) (σ : Finset V)
    (hσ : σ ∈ A.faces) (w : stdSimplex ℝ σ) : (faceMap A σ hσ w).coords.support ⊆ σ := by
  intro v hv
  by_contra h
  exact Finsupp.mem_support_iff.1 hv (by simp [faceMap, h])

/-- The abstract complex underlying a geometric complex has the same realization, when the
geometric complex is locally finite. -/
theorem realization_homeo {N : ℕ} (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (hlf : ∀ x ∈ K.space, ∃ O ∈ 𝓝 x,
      {s ∈ K.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) :
    ∃ (A : AbstractSimplicialComplex K.vertices) (φ : Realization A ≃ₜ K.space),
      (∀ σ : Finset K.vertices, σ ∈ A.faces ↔ σ.map (Embedding.subtype _) ∈ K.faces) ∧
      ∀ (σ : Finset K.vertices) (hσ : σ ∈ A.faces) (w : stdSimplex ℝ σ),
        (φ (faceMap A σ hσ w)).1 = ∑ v : σ, w.1 v • v.1.1 := by
  classical
  let j : K.vertices ↪ EuclideanSpace ℝ (Fin N) := Embedding.subtype _
  let A : AbstractSimplicialComplex K.vertices :=
    { faces := {σ | σ.map j ∈ K.faces}
      isRelLowerSet_faces := by
        intro σ hσ
        refine ⟨by simpa using K.nonempty_of_mem_faces hσ, fun τ hτ hne => ?_⟩
        exact K.down_closed hσ (Finset.map_subset_map.2 hτ) (by simpa using hne)
      singleton_mem := fun v => by
        show Finset.map j {v} ∈ K.faces
        rw [Finset.map_singleton]
        exact v.2 }
  have hA : ∀ σ : Finset K.vertices, σ ∈ A.faces ↔ σ.map j ∈ K.faces := fun σ => Iff.rfl
  let F : Realization A → EuclideanSpace ℝ (Fin N) := fun p => p.coords.sum fun v c => c • v.1
  -- extension of the coordinates to the ambient space
  let W : Realization A → EuclideanSpace ℝ (Fin N) → ℝ := fun p x =>
    if h : x ∈ K.vertices then p.coords ⟨x, h⟩ else 0
  have hWv : ∀ p (v : K.vertices), W p v.1 = p.coords v := fun p v => by
    simp [W, v.2]
  have hW0 : ∀ p x, 0 ≤ W p x := fun p x => by
    by_cases h : x ∈ K.vertices
    · simpa [W, h] using p.nonneg _
    · simp [W, h]
  have hWsum : ∀ p, ∑ v ∈ p.coords.support.map j, W p v = 1 := fun p => by
    rw [Finset.sum_map]
    simpa [j, hWv, Finsupp.sum] using p.sum_eq_one
  have hWF : ∀ p, ∑ v ∈ p.coords.support.map j, W p v • v = F p := fun p => by
    rw [Finset.sum_map]
    simp [j, hWv, F, Finsupp.sum]
  have hWsupp : ∀ p x, x ∉ p.coords.support.map j → W p x = 0 := fun p x hx => by
    by_cases h : x ∈ K.vertices
    · have : p.coords ⟨x, h⟩ = 0 := by
        by_contra hne
        exact hx (Finset.mem_map.2 ⟨⟨x, h⟩, Finsupp.mem_support_iff.2 hne, rfl⟩)
      simpa [W, h] using this
    · simp [W, h]
  have hFhull : ∀ p, F p ∈ convexHull ℝ ((p.coords.support.map j : Finset _) :
      Set (EuclideanSpace ℝ (Fin N))) := fun p => by
    rw [Finset.mem_convexHull']
    exact ⟨W p, fun v _ => hW0 p v, hWsum p, hWF p⟩
  have hFinj : Injective F := by
    intro p q hpq
    have hp := p.support_mem
    have hq := q.support_mem
    set s := p.coords.support.map j with hs
    set t := q.coords.support.map j with ht
    have hx : F p ∈ convexHull ℝ ((s ∩ t : Finset _) : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hp hq ⟨hFhull p, hpq ▸ hFhull q⟩
    obtain ⟨u, hu0, hu1, hu2⟩ := Finset.mem_convexHull'.1 hx
    let u' : EuclideanSpace ℝ (Fin N) → ℝ := fun v => if v ∈ s ∩ t then u v else 0
    have hsub : ∀ r : Finset (EuclideanSpace ℝ (Fin N)), s ∩ t ⊆ r →
        ∑ v ∈ r, u' v = 1 ∧ ∑ v ∈ r, u' v • v = F p := by
      intro r hr
      constructor
      · rw [← hu1, ← Finset.sum_subset hr (fun v _ hv => by simp only [u', if_neg hv])]
        exact Finset.sum_congr rfl fun v hv => by simp only [u', if_pos hv]
      · rw [← hu2, ← Finset.sum_subset hr (fun v _ hv => by simp only [u', if_neg hv, zero_smul])]
        exact Finset.sum_congr rfl fun v hv => by simp only [u', if_pos hv]
    have e1 : ∀ v, W p v = u' v := by
      intro v
      by_cases hv : v ∈ s
      · obtain ⟨a, b⟩ := hsub s Finset.inter_subset_left
        exact weights_unique s (K.indep hp) (W p) u' ((hWsum p).trans a.symm)
          ((hWF p).trans b.symm) v hv
      · rw [hWsupp p v hv]; simp [u', hv]
    have e2 : ∀ v, W q v = u' v := by
      intro v
      by_cases hv : v ∈ t
      · obtain ⟨a, b⟩ := hsub t Finset.inter_subset_right
        exact weights_unique t (K.indep hq) (W q) u' ((hWsum q).trans a.symm)
          ((hWF q).trans (hpq.symm.trans b.symm)) v hv
      · rw [hWsupp q v hv]; simp [u', hv]
    have : p.coords = q.coords := by
      ext v
      rw [← hWv p, ← hWv q, e1, e2]
    cases p; cases q; cases this; rfl
  have hFface : ∀ (σ : Finset K.vertices) (hσ : σ ∈ A.faces) (w : stdSimplex ℝ σ),
      F (faceMap A σ hσ w) = ∑ v : σ, w.1 v • v.1.1 := by
    intro σ hσ w
    have hsub : (faceMap A σ hσ w).coords.support ⊆ σ := faceMap_support A σ hσ w
    refine (Finsupp.sum_of_support_subset _ hsub (fun v c => c • v.1)
      (fun _ _ => zero_smul _ _)).trans ?_
    rw [← Finset.sum_coe_sort σ]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : (faceMap A σ hσ w).coords v.1 = w.1 v := by
      simp [faceMap, v.2]
    rw [this]
  have hspace : ∀ p, F p ∈ K.space := fun p => K.convexHull_subset_space p.support_mem (hFhull p)
  let G : Realization A → K.space := fun p => ⟨F p, hspace p⟩
  have hGsurj : Surjective G := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.1 hx
    obtain ⟨u, hu0, hu1, hu2⟩ := Finset.mem_convexHull'.1 hxs
    have hv : ∀ v ∈ s, v ∈ K.vertices := fun v hv =>
      K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _)
    let σ : Finset K.vertices := s.subtype (· ∈ K.vertices)
    have hσs : σ.map j = s := by
      ext v
      simp only [σ, j, Finset.mem_map, Finset.mem_subtype, Embedding.coe_subtype]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨⟨v, hv v h⟩, h, rfl⟩⟩
    have hσ : σ ∈ A.faces := by rw [hA, hσs]; exact hs
    have hsum : ∀ (β : Type) [AddCommMonoid β] (f : EuclideanSpace ℝ (Fin N) → β),
        ∑ v : σ, f v.1.1 = ∑ v ∈ s, f v := by
      intro β _ f
      rw [Finset.sum_coe_sort σ (fun v : K.vertices => f v.1), ← hσs, Finset.sum_map]
      rfl
    refine ⟨faceMap A σ hσ ⟨fun v => u v.1.1, fun v => hu0 _ ?_, ?_⟩, Subtype.ext ?_⟩
    · exact Finset.mem_subtype.1 v.2
    · rw [hsum ℝ u, hu1]
    · show F _ = x
      rw [hFface, hsum _ (fun v => u v • v), hu2]
  have hfcont : ∀ (σ : Finset K.vertices) (hσ : σ ∈ A.faces), Continuous (faceMap A σ hσ) := by
    intro σ hσ
    exact continuous_iSup_rng (i := (⟨σ, hσ⟩ : A.faces)) continuous_coinduced_rng
  have hGf : ∀ (σ : Finset K.vertices) (hσ : σ ∈ A.faces),
      Continuous fun w => G (faceMap A σ hσ w) := by
    intro σ hσ
    refine Continuous.subtype_mk ?_ _
    simp only [hFface]
    exact continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have hGcont : Continuous G := by
    refine continuous_iSup_dom.2 fun σ => ?_
    exact continuous_coinduced_dom.2 (hGf σ.1 σ.2)
  have hGclosed : IsClosedMap G := by
    intro Z hZ
    have hZe : G '' Z = ⋃ σ : A.faces,
        (fun w => G (faceMap A σ.1 σ.2 w)) '' (faceMap A σ.1 σ.2 ⁻¹' Z) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hsum : ∑ v : p.coords.support, p.coords v.1 = 1 := by
          rw [Finset.sum_coe_sort p.coords.support (fun v => p.coords v)]; exact p.sum_eq_one
        have hface : faceMap A p.coords.support p.support_mem
            ⟨fun v => p.coords v.1, fun v => p.nonneg _, hsum⟩ = p := by
          apply hFinj
          rw [hFface]
          exact Finset.sum_coe_sort p.coords.support (fun v => p.coords v • v.1)
        exact ⟨⟨_, p.support_mem⟩, _, by rw [hface]; exact hp, by rw [hface]⟩
      · rintro ⟨σ, w, hw, rfl⟩
        exact ⟨_, hw, rfl⟩
    rw [hZe]
    refine LocallyFinite.isClosed_iUnion ?_ ?_
    · intro y
      obtain ⟨O, hO, hfin⟩ := hlf y.1 y.2
      refine ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO, ?_⟩
      have hinj : Injective fun σ : A.faces => σ.1.map j := fun a b h =>
        Subtype.ext (Finset.map_injective j h)
      refine (hfin.preimage hinj.injOn).subset ?_
      rintro σ ⟨_, ⟨w, _, rfl⟩, hyO⟩
      refine ⟨σ.2, F (faceMap A σ.1 σ.2 w), ?_, hyO⟩
      refine convexHull_mono ?_ (hFhull _)
      exact_mod_cast Finset.map_subset_map.2 (faceMap_support A σ.1 σ.2 w)
    · intro σ
      exact ((hZ.preimage (hfcont σ.1 σ.2)).isCompact.image (hGf σ.1 σ.2)).isClosed
  refine ⟨A, (Equiv.ofBijective G ⟨fun p q h => hFinj (congrArg Subtype.val h), hGsurj⟩
    ).toHomeomorphOfContinuousClosed hGcont hGclosed, hA, ?_⟩
  intro σ hσ w
  exact hFface σ hσ w

/-- Affine parametrization of a full geometric simplex by the standard simplex. -/
theorem simplex_param {n N : ℕ} (t : Finset (EuclideanSpace ℝ (Fin N)))
    (ht : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin N))) (w : Fin (n + 1) ≃ t) :
    ∃ (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)),
      (∀ x, HasFDerivAt B L x) ∧ ContDiff ℝ ∞ B ∧ Injective B ∧ Injective L ∧
      (∀ v, L v ∈ vectorSpan ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ x ∈ stdSimplexInRn n n, B x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
      ∀ x, B x = (1 - ∑ i, x i) • (w 0).1 + ∑ i : Fin n, x i • (w i.succ).1 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
      ((w i.succ).1 - (w 0).1)
  have hL : ∀ x, L x = ∑ i, x i • ((w i.succ).1 - (w 0).1) := fun x => by
    simp [L]
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun x => (w 0).1 + L x
  have hB : ∀ x, B x = (1 - ∑ i, x i) • (w 0).1 + ∑ i : Fin n, x i • (w i.succ).1 := fun x => by
    simp only [B, hL, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
    abel
  have hLinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hp : AffineIndependent ℝ (fun j => (w j).1) := ht.comp_embedding w.toEmbedding
    have h0 := affineIndependent_iff.1 hp Finset.univ
      (Fin.cons (-∑ i, x i) (fun i => x i) : Fin (n + 1) → ℝ)
      (by rw [Fin.sum_univ_succ]; simp)
      (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hL] at hx
        simp only [smul_sub, Finset.sum_sub_distrib] at hx
        rw [neg_smul, Finset.sum_smul, ← hx]
        abel)
    ext i
    simpa using h0 i.succ (Finset.mem_univ _)
  refine ⟨B, L, fun x => L.hasFDerivAt.const_add _, contDiff_const.add L.contDiff, ?_, hLinj, ?_,
    ?_, hB⟩
  · intro x y hxy
    exact hLinj (add_left_cancel hxy)
  · intro v
    rw [hL]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (w i.succ).2 (w 0).2)
  · intro x hx
    have := (convex_convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))).sum_mem
      (t := Finset.univ) (w := (Fin.cons (1 - ∑ i, x i) (fun i => x i) : Fin (n + 1) → ℝ))
      (z := fun j => (w j).1)
      (fun j _ => by
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hx.2.2
        · simpa using hx.1 i)
      (by rw [Fin.sum_univ_succ]; simp)
      (fun j _ => subset_convexHull ℝ _ (w j).2)
    rw [Fin.sum_univ_succ] at this
    rw [hB]
    simpa using this

theorem isCompact_stdSimplexInRn (n k : ℕ) : IsCompact (stdSimplexInRn n k) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) => x i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
    refine IsClosed.inter (s₁ := {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i}) ?_
      (IsClosed.inter (s₁ := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, k ≤ i.val → x i = 0})
        ?_ ?_)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hc i) continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => hc i) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.2 ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hx.2.2
    have h1 : x i ≤ 1 :=
      (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2.2
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1 i]

theorem sum_castLE {β : Type*} [AddCommMonoid β] {n k : ℕ} (hk : k ≤ n) (f : Fin n → β)
    (hf : ∀ i : Fin n, k ≤ i.val → f i = 0) : ∑ j : Fin k, f (Fin.castLE hk j) = ∑ i, f i := by
  rw [← Finset.sum_image (f := f) (g := Fin.castLE hk) (fun _ _ _ _ h => Fin.castLE_injective hk h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
  by_contra hlt
  exact hi (Finset.mem_image.mpr ⟨⟨i.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- Every point of a closed simplex is hit by the parametrization of the statement. -/
theorem simplexMap_surj {V : Type*} (K : AbstractSimplicialComplex V) (σ : Finset V)
    (hσ : σ ∈ K.faces) {n k : ℕ} (hk : k ≤ n) (e : Fin (k + 1) ≃ σ) (w : stdSimplex ℝ σ) :
    ∃ x : stdSimplexInRn n k, simplexMap K σ hσ hk e x = faceMap K σ hσ w := by
  let c : Fin n → ℝ := fun i => if h : i.val < k then w.1 (e (Fin.succ ⟨i.val, h⟩)) else 0
  have hc0 : ∀ i : Fin n, k ≤ i.val → c i = 0 := fun i hi => dif_neg (not_lt.2 hi)
  have hcj : ∀ j : Fin k, c (Fin.castLE hk j) = w.1 (e j.succ) := fun j => dif_pos j.2
  have hsum : w.1 (e 0) + ∑ i, c i = 1 := by
    rw [← sum_castLE hk c hc0]
    simp only [hcj]
    rw [← Fin.sum_univ_succ (fun j => w.1 (e j)), Equiv.sum_comp e w.1]
    exact w.2.2
  let x : stdSimplexInRn n k := ⟨WithLp.toLp 2 c, by
    refine ⟨fun i => ?_, hc0, ?_⟩
    · show 0 ≤ c i
      by_cases h : i.val < k
      · simp only [c, dif_pos h]; exact w.2.1 _
      · simp only [c, dif_neg h]; exact le_rfl
    · show ∑ i, c i ≤ 1
      linarith [w.2.1 (e 0)]⟩
  refine ⟨x, congrArg (faceMap K σ hσ) (Subtype.ext (funext fun v => ?_))⟩
  obtain ⟨j, rfl⟩ := e.surjective v
  show (toStdSimplex hk x).1 (e.symm (e j)) = _
  rw [e.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · show 1 - ∑ i, c i = _
    linarith
  · exact hcj i

/-- A locally finite polyhedron near `M` on which a smooth map restricts to a homeomorphism that
is an immersion on the top simplices gives a non-cuspy triangulation. -/
theorem assemble {n N : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (hlf : ∀ x ∈ K.space, ∃ O ∈ 𝓝 x,
      {s ∈ K.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1)
    (r : EuclideanSpace ℝ (Fin N) → M) (U : Set (EuclideanSpace ℝ (Fin N))) (hU : IsOpen U)
    (hKU : K.space ⊆ U) (hr : ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U)
    (h : K.space ≃ₜ M) (hh : ∀ x, h x = r x)
    (hder : ∀ t ∈ K.faces, t.card = n + 1 →
      ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
      ∀ v ∈ vectorSpan ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
        mfderiv (𝓡 N) (𝓡 n) r x v = 0 → v = 0) :
    ∃ (V : Type) (A : AbstractSimplicialComplex V), Nonempty (NonCuspyTriangulation A n M) := by
  classical
  obtain ⟨A, φ, hA, hφ⟩ := realization_homeo K hlf
  refine ⟨K.vertices, A, ⟨⟨φ.trans h, fun σ hσ => ?_, fun σ hσ k hk e => ?_⟩⟩⟩
  · obtain ⟨t, -, hst, htc⟩ := hpure _ ((hA σ).1 hσ)
    have := Finset.card_le_card hst
    rwa [Finset.card_map, htc] at this
  · obtain ⟨t, htK, hst, htc⟩ := hpure _ ((hA σ).1 hσ)
    -- enumerate the vertices of `t`, starting with those of `σ`
    let f : Fin (n + 1) → EuclideanSpace ℝ (Fin N) := fun i =>
      if hi : i.val < k + 1 then (e ⟨i.val, hi⟩).1.1 else 0
    have hfe : ∀ j : Fin (k + 1), f (Fin.castLE (Nat.succ_le_succ hk) j) = (e j).1.1 := fun j => dif_pos j.2
    obtain ⟨w, hw⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := t)
      (by rw [Fintype.card_fin, htc]) (s := {i : Fin (n + 1) | i.val < k + 1}) (f := f)
      (by
        intro i (hi : i.val < k + 1)
        refine hst (Finset.mem_map.2 ⟨(e ⟨i.val, hi⟩).1, (e ⟨i.val, hi⟩).2, ?_⟩)
        have hfi : f i = (e ⟨i.val, hi⟩).1.1 := dif_pos hi
        exact hfi.symm)
      (by
        intro a (ha : a.val < k + 1) b (hb : b.val < k + 1) hab
        simp only [f, dif_pos ha, dif_pos hb] at hab
        have := e.injective (Subtype.ext (Subtype.ext hab))
        exact Fin.ext (Fin.mk.inj_iff.1 this))
    have hwe : ∀ j : Fin (k + 1), (w (Fin.castLE (Nat.succ_le_succ hk) j)).1 = (e j).1.1 :=
      fun j => (hw _ j.2).trans (hfe j)
    obtain ⟨B, L, hBL, hBs, hBinj, hLinj, hLspan, hBhull, hB⟩ := simplex_param t (K.indep htK) w
    have hsub : stdSimplexInRn n k ⊆ stdSimplexInRn n n := fun x hx =>
      ⟨hx.1, fun i hi => absurd i.2 (not_lt.2 hi), hx.2.2⟩
    have hBK : ∀ x ∈ stdSimplexInRn n k, B x ∈ K.space := fun x hx =>
      K.convexHull_subset_space htK (hBhull x (hsub hx))
    -- `B` is compatible with the parametrization used in the statement
    have hBφ : ∀ x : stdSimplexInRn n k, (φ (simplexMap A σ hσ hk e x)).1 = B x.1 := by
      intro x
      rw [simplexMap, hφ, hB]
      rw [← Equiv.sum_comp e]
      have h1 : ∀ j, (equivStdSimplex e (toStdSimplex hk x)).1 (e j) = (toStdSimplex hk x).1 j :=
        fun j => congrArg (toStdSimplex hk x).1 (e.symm_apply_apply j)
      simp only [h1]
      rw [Fin.sum_univ_succ, ← sum_castLE hk (fun i => x.1 i • (w i.succ).1)
        (fun i hi => by simp only [x.2.2.1 i hi, zero_smul])]
      congr 1
      · rw [← hwe 0]; rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hwe j.succ]; rfl
    have hO : IsOpen (B ⁻¹' U) := hU.preimage hBs.continuous
    have hg : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun x => r (B x)) (B ⁻¹' U) :=
      hr.comp hBs.contMDiff.contMDiffOn (fun x hx => hx)
    obtain ⟨U', V', hCU, Φ, hΦ⟩ := exists_diffeo (fun x => r (B x)) (B ⁻¹' U) hO hg
      (stdSimplexInRn n k) (isCompact_stdSimplexInRn n k) (fun x hx => hKU (hBK x hx))
      (fun x hx y hy hxy => by
        have h1 : h ⟨B x, hBK x hx⟩ = h ⟨B y, hBK y hy⟩ := by rw [hh, hh]; exact hxy
        exact hBinj (congrArg Subtype.val (h.injective h1)))
      (fun x hx => by
        have hBx : B x ∈ U := hKU (hBK x hx)
        have h1 : MDifferentiableAt (𝓡 N) (𝓡 n) r (B x) :=
          (hr.contMDiffAt (hU.mem_nhds hBx)).mdifferentiableAt (by simp)
        have h2 : HasMFDerivAt (𝓡 n) (𝓡 N) B x L := (hBL x).hasMFDerivAt
        have h3 := (h1.hasMFDerivAt.comp x h2).mfderiv
        have h4 : mfderiv (𝓡 n) (𝓡 n) (fun x => r (B x)) x
            = (mfderiv (𝓡 N) (𝓡 n) r (B x)).comp L := h3
        intro a b hab
        rw [h4] at hab
        have h5 : mfderiv (𝓡 N) (𝓡 n) r (B x) (L a - L b) = 0 :=
          ((mfderiv (𝓡 N) (𝓡 n) r (B x)).map_sub (L a) (L b)).trans (sub_eq_zero.2 hab)
        exact hLinj (sub_eq_zero.1 (hder t htK htc (B x) (hBhull x (hsub hx)) (L a - L b)
          (Submodule.sub_mem _ (hLspan a) (hLspan b)) h5)))
    have hval : ∀ x : stdSimplexInRn n k,
        (Φ ⟨x.1, hCU x.2⟩).1 = (φ.trans h) (simplexMap A σ hσ hk e x) := by
      intro x
      rw [hΦ, Homeomorph.trans_apply, hh, hBφ]
    refine ⟨U', V', hCU, Φ, ?_, hval⟩
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := simplexMap_surj A σ hσ hk e p
    rw [← hx, ← hval x]
    exact (Φ _).2

/-- A second countable Hausdorff manifold in any universe is diffeomorphic to one in `Type`. -/
theorem exists_small_model {n : ℕ} (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : SecondCountableTopology S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S) (_ : IsManifold (𝓡 n) ∞ S),
      Nonempty (S ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  have hsmall : Small.{0} M := by
    have hc : Countable (TopologicalSpace.countableBasis M) :=
      (TopologicalSpace.countable_countableBasis M).to_subtype
    refine small_of_injective
      (f := fun x : M => {b : TopologicalSpace.countableBasis M | x ∈ b.1}) ?_
    intro x y hxy
    by_contra hne
    obtain ⟨b, hb, hxb, hbs⟩ := (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open
      (show x ∈ ({y}ᶜ : Set M) from hne) isOpen_compl_singleton
    exact hbs ((Set.ext_iff.1 hxy ⟨b, hb⟩).1 hxb) rfl
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Shrink.{0} M) :=
    { atlas := (fun c => e.toOpenPartialHomeomorph.trans c) ''
        atlas (EuclideanSpace ℝ (Fin n)) M
      chartAt := fun x => e.toOpenPartialHomeomorph.trans (chartAt _ (e x))
      mem_chart_source := fun x => by simp
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas _ _, rfl⟩ }
  have hman : IsManifold (𝓡 n) ∞ (Shrink.{0} M) := by
    refine @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ ⟨?_⟩
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine (contDiffGroupoid ∞ (𝓡 n)).mem_of_eqOnSource
      ((contDiffGroupoid ∞ (𝓡 n)).compatible hc hc') ⟨?_, ?_⟩
    · ext x
      simp
    · intro x _
      simp
  have hchart : ∀ x : Shrink.{0} M, ∀ y, chartAt (EuclideanSpace ℝ (Fin n)) x y
      = chartAt (EuclideanSpace ℝ (Fin n)) (e x) (e y) := fun x y => rfl
  have h1 : ContMDiff (𝓡 n) (𝓡 n) ∞ e := by
    intro x
    have hx : e x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x)).source := mem_chart_source _ _
    have a : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) x) x :=
      contMDiffOn_chart.contMDiffAt ((chartAt _ x).open_source.mem_nhds (mem_chart_source _ x))
    have b : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) (e x)).symm
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt _ (e x)).open_target.mem_nhds ((chartAt _ (e x)).map_source hx))
    refine (b.comp x a).congr_of_eventuallyEq ?_
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) (e x)).open_source.mem_nhds hx)] with y hy
    exact ((chartAt (EuclideanSpace ℝ (Fin n)) (e x)).left_inv hy).symm
  have h2 : ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm := by
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    have hx : e x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x)).source := mem_chart_source _ _
    have a : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) (e x)) (e x) :=
      contMDiffOn_chart.contMDiffAt ((chartAt _ (e x)).open_source.mem_nhds hx)
    have b : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm
        (chartAt (EuclideanSpace ℝ (Fin n)) (e x) (e x)) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt _ x).open_target.mem_nhds ((chartAt _ x).map_source (mem_chart_source _ x)))
    refine (b.comp (e x) a).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) (e x)).open_source.mem_nhds hx] with y hy
    show e.symm y = e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x)).symm
      (chartAt (EuclideanSpace ℝ (Fin n)) (e x) y))
    rw [(chartAt (EuclideanSpace ℝ (Fin n)) (e x)).left_inv hy]
  exact ⟨Shrink.{0} M, inferInstance, e.symm.t2Space, e.secondCountableTopology, cs, hman,
    ⟨{ toEquiv := e.toEquiv, contMDiff_toFun := h1, contMDiff_invFun := h2 }⟩⟩

theorem empty_case {n : ℕ} (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsEmpty M] :
    ∃ (V : Type) (K : AbstractSimplicialComplex V), Nonempty (NonCuspyTriangulation K n M) := by
  let A : AbstractSimplicialComplex Empty :=
    { faces := ∅, isRelLowerSet_faces := isRelLowerSet_empty, singleton_mem := fun v => v.elim }
  have hR : IsEmpty (Realization A) := ⟨fun p => p.support_mem⟩
  exact ⟨Empty, A, ⟨⟨⟨Equiv.equivOfIsEmpty _ _, continuous_iff_continuousAt.2 fun x => hR.elim x,
    continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩, fun σ hσ => hσ.elim,
    fun σ hσ => hσ.elim⟩⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_309734.main := by
  intro h1 h2 n M _ _ _ _ _
  obtain ⟨S, _, _, _, _, _, ⟨e⟩⟩ := exists_small_model (n := n) M
  rcases isEmpty_or_nonempty S with hS | hS
  · have : IsEmpty M := e.symm.toEquiv.isEmpty
    exact empty_case M
  obtain ⟨N, i, hi, hic, hid⟩ := exists_closed_embedding (n := n) (M := S)
  obtain ⟨U, r, hU, hiU, hr, hri⟩ := h1 n N S i hi hic hid
  obtain ⟨K, hKU, hlf, hpure, ⟨h, hh⟩, hder⟩ := h2 n N S i hi hic hid U r hU hiU hr hri
  refine assemble K hlf hpure (fun x => e (r x)) U hU hKU
    (e.contMDiff.comp_contMDiffOn hr) (h.trans e.toHomeomorph)
    (fun x => congrArg e (hh x)) ?_
  intro t ht htc x hx v hv hv0
  refine hder t ht htc x hx v hv ?_
  have hxU : x ∈ U := hKU (K.convexHull_subset_space ht hx)
  have a : MDifferentiableAt (𝓡 N) (𝓡 n) r x :=
    (hr.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have b : MDifferentiableAt (𝓡 n) (𝓡 n) e (r x) := e.contMDiff.mdifferentiable (by simp) (r x)
  have c : mfderiv (𝓡 N) (𝓡 n) (fun x => e (r x)) x
      = (mfderiv (𝓡 n) (𝓡 n) e (r x)).comp (mfderiv (𝓡 N) (𝓡 n) r x) := mfderiv_comp x b a
  rw [c] at hv0
  have d : Injective (mfderiv (𝓡 n) (𝓡 n) e (r x)) := by
    rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) (r x)).injective
  exact d (hv0.trans (ContinuousLinearMap.map_zero _).symm)

end OMA.R_mo_309734_R1
