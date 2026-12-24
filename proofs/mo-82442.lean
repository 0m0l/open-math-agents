import OMAStatements.S_mo_82442

/-!
A continuous metric-valued function on a long ray stabilizes by continuity
at suprema of increasing sequences. A countable dense family of parameters
gives one cutoff for the entire cylinder. Approximate the common slice,
then cut off the residual and apply ordinary smooth approximation on a
σ-compact open submanifold. The support bound allows extension by zero.
The initial-ray cover witnesses failure of paracompactness.
-/


open Set Filter Topology

namespace LongWhitney

variable {L Y : Type*} [ConditionallyCompleteLinearOrder L] [TopologicalSpace L]
    [OrderTopology L] [Nonempty L] [MetricSpace Y]

/-- If every sequence is bounded, a continuous metric-valued map has a tail
of arbitrarily small oscillation. Otherwise its successive oscillations
give a monotone sequence violating continuity at its supremum. -/
theorem small_tail (bounded : ∀ s : ℕ → L, BddAbove (range s))
    {f : L → Y} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ∀ b, a ≤ b → dist (f a) (f b) < ε := by
  classical
  by_contra! bad
  choose step hstep hdist using bad
  let s : ℕ → L := Nat.rec (Classical.arbitrary L) (fun _ x => step x)
  have hs (n : ℕ) : s (n+1) = step (s n) := rfl
  have mono : Monotone s := monotone_nat_of_le_succ fun n => hstep (s n)
  have hconv := hf.continuousAt.tendsto.comp (tendsto_atTop_ciSup mono (bounded s))
  have hshift := hconv.comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun n => dist (f (s n)) (f (s (n+1)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, dist_self] using hconv.dist hshift
  obtain ⟨n, hn⟩ := (hzero.eventually_lt_const hε).exists
  exact (not_lt_of_ge (hdist (s n))) hn

/-- A single tail has zero oscillation. -/
theorem constant_tail (bounded : ∀ s : ℕ → L, BddAbove (range s))
    {f : L → Y} (hf : Continuous f) :
    ∃ a, ∀ b, a ≤ b → f b = f a := by
  have tails (n : ℕ) := small_tail bounded hf (ε := 1 / (n+1 : ℝ)) (by positivity)
  choose a ha using tails
  obtain ⟨t, ht⟩ := bounded a
  have hle (n : ℕ) : a n ≤ t := ht (mem_range_self n)
  refine ⟨t, fun b hb => ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos (dist_pos.mpr hne))
  have h₁ := ha n t (hle n)
  have h₂ := ha n b ((hle n).trans hb)
  have h₃ := dist_triangle (f b) (f (a n)) (f t)
  rw [dist_comm (f (a n)) (f b)] at h₂
  linarith

end LongWhitney


open Set Function Filter Topology TopologicalSpace
namespace LongWhitney

variable {L P Y : Type*} [ConditionallyCompleteLinearOrder L] [TopologicalSpace L]
    [OrderTopology L] [Nonempty L] [TopologicalSpace P] [MetricSpace Y]

/-- Separable parameter spaces have a common stabilization point for a
jointly continuous family. Individual parameters may have different cutoffs. -/
theorem constant_tail_family [SeparableSpace P]
    (bounded : ∀ s : ℕ → L, BddAbove (range s))
    {f : L × P → Y} (hf : Continuous f) :
    ∃ a, ∀ b, a ≤ b → ∀ y, f (b,y) = f (a,y) := by
  classical
  cases isEmpty_or_nonempty P with
  | inl hp => exact ⟨Classical.arbitrary L, fun _ _ y => isEmptyElim y⟩
  | inr hp =>
    obtain ⟨d, hd⟩ := exists_dense_seq P
    have h (n : ℕ) := constant_tail bounded (hf.comp (continuous_id.prodMk (continuous_const (y := d n))))
    choose a ha using h
    obtain ⟨t, ht⟩ := bounded a
    refine ⟨t, fun b hb => ?_⟩
    have hc (x : L) : Continuous (fun y => f (x,y)) :=
      hf.comp (continuous_const.prodMk continuous_id)
    have heq : (fun y => f (b,y)) = (fun y => f (t,y)) := by
      apply hd.equalizer (hc b) (hc t)
      funext n
      have hn : a n ≤ t := ht (mem_range_self n)
      exact (ha n b (hn.trans hb)).trans (ha n t hn).symm
    exact congrFun heq

/-- The initial rays cover the order and no countable selection does. -/
theorem not_lindelof [NoMaxOrder L] (bounded : ∀ s : ℕ → L, BddAbove (range s)) :
    ¬ IsLindelof (univ : Set L) := by
  intro h
  have cov : (univ : Set L) ⊆ ⋃ a : L, Iio a := by
    intro x _
    obtain ⟨a, hxa⟩ := exists_gt x
    exact mem_iUnion.mpr ⟨a,hxa⟩
  obtain ⟨s, hs, hc⟩ := h.elim_countable_subcover Iio (fun _ => isOpen_Iio) cov
  obtain ⟨v, hv⟩ := countable_iff_exists_subset_range.mp hs
  obtain ⟨t, ht⟩ := bounded v
  obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hc (mem_univ t))
  exact not_lt_of_ge (ht (hv hu)) htu

end LongWhitney


open Set Filter Topology TopologicalSpace
namespace LongWhitney

variable {L : Type*} [ConditionallyCompleteLinearOrder L] [TopologicalSpace L]
    [OrderTopology L] [Nonempty L] [NoMaxOrder L]

/-- The initial-ray cover has no locally finite refinement. -/
theorem not_paracompact (bounded : ∀ s : ℕ → L, BddAbove (range s)) :
    ¬ ParacompactSpace L := by
  intro hp
  have cov : (⋃ a : L, Iio a) = univ := iUnion_eq_univ_iff.mpr exists_gt
  obtain ⟨v, -, hv, hloc, hsub⟩ := precise_refinement Iio (fun _ => isOpen_Iio) cov
  choose step hs using iUnion_eq_univ_iff.mp hv
  let s : ℕ → L := Nat.rec (Classical.arbitrary L) (fun _ x => step x)
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun n => hsub (step (s n)) (hs (s n))
  obtain ⟨u, hu, hfin⟩ := hloc (⨆ n, s n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop_ciSup hmono.monotone (bounded s)) hu)
  have hfinite : (range (fun n : ℕ => s (N+n+1))).Finite := by
    apply hfin.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨s (N+n),hs (s (N+n)),hN _ (Nat.le_add_right N n)⟩
  apply (infinite_range_of_injective (f := fun n : ℕ => s (N+n+1)) ?_) hfinite
  intro m n e
  have : N + m + 1 = N + n + 1 := hmono.injective e
  omega

theorem cylinder_topology {P : Type*} [TopologicalSpace P] [T1Space P] [Nonempty P]
    (bounded : ∀ s : ℕ → L, BddAbove (range s)) :
    (¬ ParacompactSpace (L × P)) ∧ (¬ SecondCountableTopology (L × P)) := by
  let y := Classical.arbitrary P
  have emb : IsClosedEmbedding (fun x : L => (x,y)) :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_id.prodMk continuous_const) (fun _ _ e => congrArg Prod.fst e) (isClosedMap_prodMk_right y)
  refine ⟨fun _ => not_paracompact bounded emb.paracompactSpace, fun _ => not_lindelof bounded ?_⟩
  have sur : Function.Surjective (Prod.fst : L × P → L) := fun x => ⟨(x,y),rfl⟩
  rw [← sur.range_eq]
  exact isLindelof_range continuous_fst

end LongWhitney


open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold

namespace LongWhitney

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Extend a relative approximation from a σ-compact open part of an
arbitrary Hausdorff manifold. The approximant agrees with zero everywhere
that the original map does. -/
theorem localize_zero {U : Opens M} [SigmaCompactSpace U]
    {S : Set M} (hS : IsClosed S) (hSU : S ⊆ U)
    {f : M → F} {ε : M → ℝ} (hf : Continuous f) (hε : Continuous ε)
    (he : ∀ x, 0 < ε x) (hsupp : support f ⊆ S) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ,F) ∞ g ∧
      (∀ x, dist (g x) (f x) < ε x) ∧ support g ⊆ support f := by
  classical
  obtain ⟨u, hu, hs⟩ := (hf.comp (continuous_subtype_val (p := fun x => x ∈ U))).exists_contMDiff_approx
    I (⊤ : ℕ∞) (hε.comp continuous_subtype_val) (fun x => he x)
  let g (x : M) : F := if h : x ∈ U then u ⟨x,h⟩ else 0
  have hres (x : U) : g x = u x := dif_pos x.property
  have hsub : support g ⊆ support f := by
    intro x hx
    by_cases h : x ∈ U
    · have hu' : u ⟨x,h⟩ ≠ 0 := by simpa only [mem_support,g,dif_pos h] using hx
      exact hs (a := ⟨x,h⟩) hu'
    · exact False.elim (hx (dif_neg h))
  refine ⟨g, fun x => ?_, fun x => ?_, hsub⟩
  · by_cases h : x ∈ U
    · apply (contMDiffAt_subtype_iff (U := U) (x := ⟨x,h⟩)).mp
      simpa only [hres] using u.contMDiff.contMDiffAt (x := ⟨x,h⟩)
    · have hx : x ∈ Sᶜ := fun h' => h (hSU h')
      apply (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [hS.isOpen_compl.eventually_mem hx] with y hy
      exact not_ne_iff.mp fun hne => hy (hsupp (hsub hne))
  · by_cases h : x ∈ U
    · simpa only [g,dif_pos h,Function.comp_apply] using hu ⟨x,h⟩
    · have hfx : f x = 0 := not_ne_iff.mp fun hx => h (hSU (hsupp hx))
      simpa [g,h,hfx] using he x

end LongWhitney


open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold

namespace LongWhitney

variable {L P F E D H K : Type*}
  [ConditionallyCompleteLinearOrder L] [TopologicalSpace L] [OrderTopology L]
  [Nonempty L] [NoMaxOrder L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace K] (J : ModelWithCorners ℝ D K)
  [ChartedSpace H L] [IsManifold I ∞ L]
  [TopologicalSpace P] [T2Space P] [ChartedSpace K P] [IsManifold J ∞ P]
  [SeparableSpace P] [SigmaCompactSpace P]

/-- Fine Whitney approximation on a long ray times an ordinary manifold.
The map on the entire terminal cylinder is a single smooth function of the
second variable. No countability or paracompactness of the long factor is
used. -/
theorem cylinder (bounded : ∀ s : ℕ → L, BddAbove (range s))
    (initial : ∀ a : L, IsSigmaCompact (Iio a))
    {f : L × P → F} {ε : L × P → ℝ} (hf : Continuous f) (hε : Continuous ε)
    (he : ∀ x, 0 < ε x) :
    ∃ (g : L × P → F) (h : P → F) (b : L),
      ContMDiff (I.prod J) 𝓘(ℝ,F) ∞ g ∧ ContMDiff J 𝓘(ℝ,F) ∞ h ∧
      (∀ x, dist (g x) (f x) < ε x) ∧ ∀ x, b ≤ x → ∀ y, g (x,y) = h y := by
  classical
  obtain ⟨a, ha⟩ := constant_tail_family bounded (hf.prodMk hε)
  have hf_tail {x} (hx : a ≤ x) (y : P) : f (x,y) = f (a,y) := congrArg Prod.fst (ha x hx y)
  have he_tail {x} (hx : a ≤ x) (y : P) : ε (x,y) = ε (a,y) := congrArg Prod.snd (ha x hx y)
  have hf_slice : Continuous (fun y => f (a,y)) := hf.comp (continuous_const.prodMk continuous_id)
  have he_slice : Continuous (fun y => ε (a,y)) := hε.comp (continuous_const.prodMk continuous_id)
  obtain ⟨h, hh, -⟩ := hf_slice.exists_contMDiff_approx J (⊤ : ℕ∞)
    (he_slice.div_const 2) (fun y => half_pos (he (a,y)))
  obtain ⟨b, hab⟩ := exists_gt a
  obtain ⟨t, hbt⟩ := exists_gt b
  have hd : Disjoint (Ici b) (Iic a) := disjoint_left.mpr fun x hbx hxa => (not_le_of_gt hab) (hbx.trans hxa)
  obtain ⟨χ, hzero, hone, hr⟩ := exists_continuous_zero_one_of_isClosed isClosed_Ici isClosed_Iic hd
  let v (z : L × P) : F := χ z.1 • (f z - h z.2)
  have hv : Continuous v := (χ.continuous.comp continuous_fst).smul (hf.sub (h.contMDiff.continuous.comp continuous_snd))
  let U : Opens (L × P) := ⟨Prod.fst ⁻¹' Iio t, isOpen_Iio.preimage continuous_fst⟩
  have hU : SigmaCompactSpace U := by
    let : SigmaCompactSpace (Iio t) := isSigmaCompact_iff_sigmaCompactSpace.mp (initial t)
    let k : Iio t × P → L × P := fun z => (z.1.1,z.2)
    have hk : Continuous k := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hrange : range k = (U : Set (L × P)) := by
      ext z
      constructor
      · rintro ⟨⟨x,y⟩,rfl⟩
        exact x.property
      · intro hz
        exact ⟨(⟨z.1,hz⟩,z.2),rfl⟩
    exact isSigmaCompact_iff_sigmaCompactSpace.mp (hrange ▸ isSigmaCompact_range hk)
  let S : Set (L × P) := Prod.fst ⁻¹' Iic b
  have hs : IsClosed S := isClosed_Iic.preimage continuous_fst
  have hsu : S ⊆ U := fun _ hz => lt_of_le_of_lt hz hbt
  have vz {x : L} (hx : b ≤ x) (y : P) : v (x,y) = 0 := by
    have hχ : χ x = 0 := hzero hx
    simp [v,hχ]
  have supp : support v ⊆ S := by
    rintro ⟨x,y⟩ hxy
    by_contra! hx
    exact hxy (vz (le_of_not_ge hx) y)
  obtain ⟨u, hu, huerr, hus⟩ := localize_zero (I.prod J) hs hsu hv (hε.div_const 2)
    (fun z => half_pos (he z)) supp
  refine ⟨fun z => u z + h z.2, h, b, hu.add (h.contMDiff.comp contMDiff_snd), h.contMDiff, ?_, ?_⟩
  · rintro ⟨x,y⟩
    let w := f (x,y) - h y
    have intermediate : dist (v (x,y) + h y) (f (x,y)) ≤ ε (x,y) / 2 := by
      rcases le_total x a with hxa | hax
      · have ho : χ x = 1 := hone hxa
        simpa [v,ho] using (half_pos (he (x,y))).le
      · have hnorm : ‖w‖ < ε (x,y) / 2 := by
          simpa only [w, ← dist_eq_norm, hf_tail hax, he_tail hax, dist_comm (f (a,y))]
            using hh y
        rw [dist_comm, dist_eq_norm]
        have hid : f (x,y) - (v (x,y) + h y) = (1 - χ x) • w := by
          simp only [sub_smul, one_smul,w,v]
          abel
        rw [hid,norm_smul,Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr x).2)]
        exact (mul_le_of_le_one_left (norm_nonneg w) (by linarith [(hr x).1])).trans hnorm.le
    have htri := dist_triangle (u (x,y) + h y) (v (x,y) + h y) (f (x,y))
    rw [dist_add_right] at htri
    linarith [huerr (x,y)]
  · intro x hx y
    have hu0 : u (x,y) = 0 := not_ne_iff.mp (fun hne => hus hne (vz hx y))
    simp [hu0]

end LongWhitney


open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold

namespace LongWhitney

variable {L P F E D H K : Type*}
  [ConditionallyCompleteLinearOrder L] [TopologicalSpace L] [OrderTopology L]
  [Nonempty L] [NoMaxOrder L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace K] (J : ModelWithCorners ℝ D K)
  [ChartedSpace H L] [IsManifold I ∞ L]
  [TopologicalSpace P] [T2Space P] [ChartedSpace K P] [IsManifold J ∞ P]
  [SeparableSpace P] [SigmaCompactSpace P] [Nonempty P]

theorem approximation (bounded : ∀ s : ℕ → L, BddAbove (range s))
    (initial : ∀ a : L, IsSigmaCompact (Iio a))
    {f : L × P → F} {ε : L × P → ℝ} (hf : Continuous f) (hε : Continuous ε)
    (he : ∀ x, 0 < ε x) :
    (¬ ParacompactSpace (L × P)) ∧ (¬ SecondCountableTopology (L × P)) ∧
    ∃ (g : L × P → F) (h : P → F) (b : L),
      ContMDiff (I.prod J) 𝓘(ℝ,F) ∞ g ∧ ContMDiff J 𝓘(ℝ,F) ∞ h ∧
      (∀ x, dist (g x) (f x) < ε x) ∧ ∀ x, b ≤ x → ∀ y, g (x,y) = h y := by
  obtain ⟨hp, hc⟩ := cylinder_topology (P := P) bounded
  exact ⟨hp, hc, cylinder I J bounded initial hf hε he⟩

end LongWhitney

theorem OMA.solution : type_of% @OMA.S_mo_82442.main := by
  intros
  apply LongWhitney.approximation <;> assumption
