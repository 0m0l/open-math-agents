import OMAStatements.S_mo_85984

open OMA.S_mo_85984

namespace OMA.P_mo_85984

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal

abbrev ShiftSpace := ℤ → Bool

/-! ### Section 1: Shift, cylinders, and measure uniqueness -/

lemma continuous_leftShift : Continuous leftShift :=
  continuous_pi fun n => continuous_apply (n + 1)

lemma measurable_leftShift : Measurable leftShift :=
  continuous_leftShift.measurable

def rightShift (x : ShiftSpace) : ShiftSpace :=
  fun n => x (n - 1)

lemma continuous_rightShift : Continuous rightShift :=
  continuous_pi fun n => continuous_apply (n - 1)

lemma measurable_rightShift : Measurable rightShift :=
  continuous_rightShift.measurable

lemma leftShift_rightShift (x : ShiftSpace) : leftShift (rightShift x) = x := by
  ext n; simp [leftShift, rightShift]

lemma rightShift_leftShift (x : ShiftSpace) : rightShift (leftShift x) = x := by
  ext n; simp [leftShift, rightShift]

lemma leftShift_iterate (k : ℕ) (x : ShiftSpace) (n : ℤ) :
    leftShift^[k] x n = x (n + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [leftShift, add_assoc, add_comm]

lemma rightShift_iterate (k : ℕ) (x : ShiftSpace) (n : ℤ) :
    rightShift^[k] x n = x (n - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [rightShift, sub_sub, add_comm]

def shiftZ (a : ℤ) (x : ShiftSpace) : ShiftSpace :=
  fun n => x (n + a)

lemma shiftZ_measurable (a : ℤ) : Measurable (shiftZ a) :=
  (continuous_pi fun n => continuous_apply (n + a)).measurable

lemma measurePreserving_rightShift {ν : Measure ShiftSpace}
    (hν : MeasurePreserving leftShift ν ν) : MeasurePreserving rightShift ν ν := by
  refine ⟨measurable_rightShift, ?_⟩
  have h1 : ν.map rightShift = (ν.map leftShift).map rightShift := by rw [hν.map_eq]
  rw [h1, Measure.map_map measurable_rightShift measurable_leftShift]
  have hcomp : rightShift ∘ leftShift = id := funext rightShift_leftShift
  rw [hcomp, Measure.map_id]

lemma measurePreserving_shiftZ {ν : Measure ShiftSpace}
    (hν : MeasurePreserving leftShift ν ν) (a : ℤ) : MeasurePreserving (shiftZ a) ν ν := by
  rcases Int.eq_nat_or_neg a with ⟨k, rfl | rfl⟩
  · have h : shiftZ (k : ℤ) = leftShift^[k] := by
      ext x n; exact (leftShift_iterate k x n).symm
    rw [h]; exact hν.iterate k
  · have h : shiftZ (-(k : ℤ)) = rightShift^[k] := by
      ext x n
      simp only [shiftZ, rightShift_iterate, sub_eq_add_neg]
    rw [h]; exact (measurePreserving_rightShift hν).iterate k

def cyl (L : ℕ) (w : Fin L → Bool) : Set ShiftSpace :=
  {x | ∀ i : Fin L, x (i : ℤ) = w i}

def finCyl (s : Finset ℤ) (f : ℤ → Bool) : Set ShiftSpace :=
  {x | ∀ i ∈ s, x i = f i}

lemma isClopen_finCyl (s : Finset ℤ) (f : ℤ → Bool) : IsClopen (finCyl s f) := by
  have h : finCyl s f = ⋂ i ∈ s, {x : ShiftSpace | x i = f i} := by
    ext x; simp [finCyl]
  rw [h]
  refine isClopen_biInter_finset fun i _ => ?_
  have hpre : {x : ShiftSpace | x i = f i} = (fun x : ShiftSpace => x i) ⁻¹' {f i} := rfl
  rw [hpre]
  exact (isClopen_discrete {f i}).preimage (continuous_apply i)

lemma isClopen_cyl (L : ℕ) (w : Fin L → Bool) : IsClopen (cyl L w) := by
  have h : cyl L w = ⋂ i : Fin L, (fun x : ShiftSpace => x (i : ℤ)) ⁻¹' {w i} := by
    ext x; simp [cyl]
  rw [h]
  exact isClopen_iInter_of_finite fun i => (isClopen_discrete {w i}).preimage (continuous_apply _)

lemma measurableSet_cyl (L : ℕ) (w : Fin L → Bool) : MeasurableSet (cyl L w) :=
  (isClopen_cyl L w).isOpen.measurableSet

lemma measurableSet_finCyl (s : Finset ℤ) (f : ℤ → Bool) : MeasurableSet (finCyl s f) :=
  (isClopen_finCyl s f).isOpen.measurableSet

def finCylFamily : Set (Set ShiftSpace) :=
  {A | A = ∅ ∨ ∃ s f, A = finCyl s f}

lemma isPiSystem_finCylFamily : IsPiSystem finCylFamily := by
  rintro A hA B hB hne
  rcases hA with rfl | ⟨s1, f1, rfl⟩
  · simp at hne
  rcases hB with rfl | ⟨s2, f2, rfl⟩
  · simp at hne
  obtain ⟨x0, hx1, hx2⟩ := hne
  right
  refine ⟨s1 ∪ s2, x0, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, finCyl, Finset.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · rw [h1 i hi, hx1 i hi]
    · rw [h2 i hi, hx2 i hi]
  · intro h
    exact ⟨fun i hi => by rw [h i (Or.inl hi), hx1 i hi],
           fun i hi => by rw [h i (Or.inr hi), hx2 i hi]⟩

lemma generateFrom_finCylFamily :
    (inferInstance : MeasurableSpace ShiftSpace) = MeasurableSpace.generateFrom finCylFamily := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace ShiftSpace) = MeasurableSpace.pi from rfl]
    refine iSup_le fun i => ?_
    intro s hs
    rcases hs with ⟨t, _, rfl⟩
    have hsub : t = ∅ ∨ t = {false} ∨ t = {true} ∨ t = Set.univ := by
      by_cases hf : false ∈ t <;> by_cases ht : true ∈ t
      · right; right; right; ext b; cases b <;> simp [hf, ht]
      · right; left; ext b; cases b <;> simp [hf, ht]
      · right; right; left; ext b; cases b <;> simp [hf, ht]
      · left; ext b; cases b <;> simp [hf, ht]
    rcases hsub with rfl | rfl | rfl | rfl
    · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{i}, fun _ => false, ?_⟩)
      ext x; simp [finCyl]
    · refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{i}, fun _ => true, ?_⟩)
      ext x; simp [finCyl]
    · exact MeasurableSet.univ
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A (rfl | ⟨s, f, rfl⟩)
    · exact MeasurableSet.empty
    · exact measurableSet_finCyl s f

lemma measure_finCyl_eq_of_cyl_eq {η ν : Measure ShiftSpace}
    (hη : MeasurePreserving leftShift η η) (hν : MeasurePreserving leftShift ν ν)
    (h_univ : η Set.univ = ν Set.univ)
    (h_cyl : ∀ L w, η (cyl L w) = ν (cyl L w))
    (s : Finset ℤ) (f : ℤ → Bool) :
    η (finCyl s f) = ν (finCyl s f) := by
  by_cases hs : s.Nonempty
  · set a := s.min' hs
    set b := s.max' hs
    set L : ℕ := (b - a).toNat + 1
    have h_range : ∀ i ∈ s, ∃ j : Fin L, a + (j : ℤ) = i := by
      intro i hi
      have h1 : a ≤ i := Finset.min'_le s i hi
      have h2 : i ≤ b := Finset.le_max' s i hi
      refine ⟨⟨(i - a).toNat, ?_⟩, ?_⟩
      · have hle : (i - a).toNat ≤ (b - a).toNat := Int.toNat_le_toNat (by omega)
        omega
      · dsimp only
        rw [Int.toNat_of_nonneg (sub_nonneg.2 h1)]
        ring
    let W : Finset (Fin L → Bool) :=
      Finset.univ.filter fun w => ∀ j : Fin L, a + (j : ℤ) ∈ s → w j = f (a + (j : ℤ))
    have hU : finCyl s f = ⋃ w ∈ W, shiftZ a ⁻¹' (cyl L w) := by
      ext x
      simp only [finCyl, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, cyl, shiftZ,
        W, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        refine ⟨fun j => x (a + (j : ℤ)), ?_, fun j => by rw [add_comm]⟩
        intro j hj
        exact hx (a + (j : ℤ)) hj
      · rintro ⟨w, hw, hxw⟩ i hi
        obtain ⟨j, rfl⟩ := h_range i hi
        have := hxw j
        rw [add_comm] at this
        rw [this, hw j hi]
    have hdisj : (W : Set (Fin L → Bool)).PairwiseDisjoint (fun w => shiftZ a ⁻¹' (cyl L w)) := by
      intro w1 _ w2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      apply hne
      ext j
      exact (hx1 j).symm.trans (hx2 j)
    have hmeas : ∀ w ∈ W, MeasurableSet (shiftZ a ⁻¹' (cyl L w)) := fun w _ =>
      (measurableSet_cyl L w).preimage (shiftZ_measurable a)
    rw [hU, measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(measurePreserving_shiftZ hη a).measure_preimage (measurableSet_cyl L w).nullMeasurableSet,
        (measurePreserving_shiftZ hν a).measure_preimage (measurableSet_cyl L w).nullMeasurableSet,
        h_cyl L w]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    have : finCyl ∅ f = Set.univ := by ext x; simp [finCyl]
    rw [this, h_univ]

lemma eq_of_cyl_eq {η ν : Measure ShiftSpace}
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (hη : MeasurePreserving leftShift η η) (hν : MeasurePreserving leftShift ν ν)
    (h_cyl : ∀ L w, η (cyl L w) = ν (cyl L w)) : η = ν := by
  refine ext_of_generate_finite finCylFamily generateFrom_finCylFamily isPiSystem_finCylFamily ?_ ?_
  · rintro A (rfl | ⟨s, f, rfl⟩)
    · simp
    · exact measure_finCyl_eq_of_cyl_eq hη hν (by simp) h_cyl s f
  · simp

def prodCylFamily : Set (Set (ShiftSpace × ShiftSpace)) :=
  {A | A = ∅ ∨ ∃ s1 f1 s2 f2, A = finCyl s1 f1 ×ˢ finCyl s2 f2}

lemma isPiSystem_prodCylFamily : IsPiSystem prodCylFamily := by
  rintro A hA B hB hne
  rcases hA with rfl | ⟨s1, f1, s2, f2, rfl⟩
  · simp at hne
  rcases hB with rfl | ⟨t1, g1, t2, g2, rfl⟩
  · simp at hne
  obtain ⟨⟨x0, y0⟩, ⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩ := hne
  right
  refine ⟨s1 ∪ t1, x0, s2 ∪ t2, y0, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_prod, finCyl, Finset.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun i hi => by rcases hi with hi | hi; exact (h1 i hi).trans (hx1 i hi).symm; exact (h3 i hi).trans (hx2 i hi).symm,
           fun j hj => by rcases hj with hj | hj; exact (h2 j hj).trans (hy1 j hj).symm; exact (h4 j hj).trans (hy2 j hj).symm⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨fun i hi => (hx i (Or.inl hi)).trans (hx1 i hi),
            fun j hj => (hy j (Or.inl hj)).trans (hy1 j hj)⟩,
           ⟨fun i hi => (hx i (Or.inr hi)).trans (hx2 i hi),
            fun j hj => (hy j (Or.inr hj)).trans (hy2 j hj)⟩⟩

lemma generateFrom_prodCylFamily :
    (inferInstance : MeasurableSpace (ShiftSpace × ShiftSpace)) =
      MeasurableSpace.generateFrom prodCylFamily := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace (ShiftSpace × ShiftSpace)) =
      MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance from rfl]
    refine sup_le ?_ ?_
    · rw [generateFrom_finCylFamily, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, rfl⟩
      rcases hA with rfl | ⟨s, f, rfl⟩
      · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
      · refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨s, f, ∅, fun _ => false, ?_⟩)
        ext ⟨x, y⟩; simp [finCyl]
    · rw [generateFrom_finCylFamily, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, rfl⟩
      rcases hA with rfl | ⟨s, f, rfl⟩
      · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
      · refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨∅, fun _ => false, s, f, ?_⟩)
        ext ⟨x, y⟩; simp [finCyl]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A (rfl | ⟨s1, f1, s2, f2, rfl⟩)
    · exact MeasurableSet.empty
    · exact (measurableSet_finCyl s1 f1).prod (measurableSet_finCyl s2 f2)

/-! ### Section 2: Mean Ergodic Theorem to Birkhoff convergence in measure -/

lemma birkhoff_tendsto_measure {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ]
    {T : α → α} (hErg : Ergodic T ρ)
    {A : Set α} (hA : MeasurableSet A)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N ≥ N0,
      ρ {z | δ < |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, A.indicator (1 : α → ℝ) (T^[k] z)) -
        (ρ A).toReal|} < ENNReal.ofReal η := by
  have hT : MeasurePreserving T ρ ρ := hErg.toMeasurePreserving
  let U : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
  have hU_norm : ‖U‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound U zero_le_one fun g => by
      rw [one_mul]
      exact le_of_eq (Lp.norm_compMeasurePreserving g hT)
  let f : Lp ℝ 2 ρ := indicatorConstLp 2 hA (measure_ne_top ρ A) (1 : ℝ)
  have h_met := U.tendsto_birkhoffAverage_orthogonalProjection hU_norm f
  let P := (U.eqLocus (1 : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ)).orthogonalProjectionOnto f
  have hP_fixed : U P = P := P.2
  have hP_ae_comp : (P : α → ℝ) ∘ T =ᵐ[ρ] (P : α → ℝ) := by
    have h1 := Lp.coeFn_compMeasurePreserving (P : Lp ℝ 2 ρ) hT
    have h2 : (U P : α → ℝ) =ᵐ[ρ] (P : α → ℝ) := by rw [hP_fixed]
    exact h1.symm.trans h2
  obtain ⟨c, hc⟩ := hErg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable (P : Lp ℝ 2 ρ)) hP_ae_comp
  have h_one_mem : MemLp (fun _ : α => (1 : ℝ)) 2 ρ := memLp_const (1 : ℝ)
  let oneLp : Lp ℝ 2 ρ := h_one_mem.toLp (fun _ => (1 : ℝ))
  have h_one_fixed : oneLp ∈ U.eqLocus (1 : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ) := by
    change U oneLp = oneLp
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving oneLp hT, h_one_mem.coeFn_toLp,
      hT.quasiMeasurePreserving.ae (h_one_mem.coeFn_toLp)] with z h1 h2 h3
    change ((Lp.compMeasurePreserving T hT oneLp : α → ℝ) z) = (oneLp : α → ℝ) z
    rw [h1, Function.comp_apply, h3, h2]
  have h_orth : inner ℝ (f - (P : Lp ℝ 2 ρ)) oneLp = 0 := by
    have hsub := Submodule.sub_starProjection_mem_orthogonal
      (K := U.eqLocus (1 : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ)) f
    rw [Submodule.mem_orthogonal] at hsub
    exact real_inner_comm oneLp (f - P) ▸ hsub oneLp h_one_fixed
  have hc_val : c = (ρ A).toReal := by
    have h_int_eq : ∫ z, (f : α → ℝ) z ∂ρ = ∫ z, (P : α → ℝ) z ∂ρ := by
      have h1 : inner ℝ (f - (P : Lp ℝ 2 ρ)) oneLp =
          ∫ z, ((f : α → ℝ) z - (P : α → ℝ) z) * 1 ∂ρ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f (P : Lp ℝ 2 ρ), h_one_mem.coeFn_toLp] with z hsub h1z
        rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, h1z, mul_comm]
      rw [h1] at h_orth
      simp only [mul_one] at h_orth
      have hf_int : Integrable (f : α → ℝ) ρ := (Lp.memLp f).integrable one_le_two
      have hP_int : Integrable (P : α → ℝ) ρ := (Lp.memLp (P : Lp ℝ 2 ρ)).integrable one_le_two
      rw [integral_sub hf_int hP_int] at h_orth
      linarith
    have h_int_f : ∫ z, (f : α → ℝ) z ∂ρ = (ρ A).toReal := by
      rw [integral_congr_ae (indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := A) (hs := hA)
        (hμs := measure_ne_top ρ A) (c := (1 : ℝ))), integral_indicator_const (1 : ℝ) hA]
      simp [Measure.real]
    have h_int_P : ∫ z, (P : α → ℝ) z ∂ρ = c := by
      rw [integral_congr_ae hc]
      simp [Function.const, Measure.real]
    linarith
  have hU_iter : ∀ k : ℕ, (U^[k] f : α → ℝ) =ᵐ[ρ] fun z => A.indicator (1 : α → ℝ) (T^[k] z) := by
    intro k
    have hiter : U^[k] f = Lp.compMeasurePreserving (E := ℝ) (p := 2) T^[k] (hT.iterate k) f := by
      have : (U : Lp ℝ 2 ρ → Lp ℝ 2 ρ)^[k] =
          (Lp.compMeasurePreserving (E := ℝ) (p := 2) T hT)^[k] := rfl
      rw [this, Lp.compMeasurePreserving_iterate]
    rw [hiter]
    have h1 := Lp.coeFn_compMeasurePreserving f (hT.iterate k)
    have h2 := (hT.iterate k).quasiMeasurePreserving.ae
      (indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := A) (hs := hA) (hμs := measure_ne_top ρ A) (c := (1 : ℝ)))
    filter_upwards [h1, h2] with z hz1 hz2
    exact hz1.trans hz2
  have h_avg_ae : ∀ N : ℕ, (↑(birkhoffAverage ℝ U _root_.id N f - (P : Lp ℝ 2 ρ)) : α → ℝ) =ᵐ[ρ]
      fun z => (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, A.indicator (1 : α → ℝ) (T^[k] z)) - (ρ A).toReal := by
    intro N
    have hsum : (↑(∑ k ∈ Finset.range N, U^[k] f) : α → ℝ) =ᵐ[ρ]
        fun z => ∑ k ∈ Finset.range N, A.indicator (1 : α → ℝ) (T^[k] z) := by
      have h1 : (↑(∑ k ∈ Finset.range N, U^[k] f) : α → ℝ) =ᵐ[ρ]
          fun z => ∑ k ∈ Finset.range N, (U^[k] f : α → ℝ) z := by
        induction N with
        | zero =>
          filter_upwards [Lp.coeFn_zero ℝ 2 ρ] with z hz
          simp [hz]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m, U^[k] f) (U^[m] f), ih] with z hadd hih
          rw [hadd, Pi.add_apply, hih, Finset.sum_range_succ]
      have h2 : ∀ᵐ z ∂ρ, ∀ k ∈ Finset.range N, (U^[k] f : α → ℝ) z = A.indicator (1 : α → ℝ) (T^[k] z) :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun k _ => hU_iter k
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1]
      exact Finset.sum_congr rfl fun k hk => hz2 k hk
    filter_upwards [Lp.coeFn_sub (birkhoffAverage ℝ U _root_.id N f) (P : Lp ℝ 2 ρ),
      Lp.coeFn_smul ((N : ℝ)⁻¹) (∑ k ∈ Finset.range N, U^[k] f), hsum, hc] with z hsub hsmul hs hp
    rw [hsub, Pi.sub_apply]
    change (↑(birkhoffAverage ℝ U _root_.id N f) : α → ℝ) z - (P : α → ℝ) z = _
    rw [birkhoffAverage, birkhoffSum]
    simp only [id_eq]
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hs, hp]
    simp [Function.const, hc_val]
  have h_norm_tendsto : Tendsto (fun N => ‖birkhoffAverage ℝ U _root_.id N f - (P : Lp ℝ 2 ρ)‖) atTop (𝓝 0) := by
    have h1 := tendsto_iff_dist_tendsto_zero.1 h_met
    simpa only [dist_eq_norm] using h1
  have h_eps : 0 < δ * Real.sqrt η := mul_pos hδ (Real.sqrt_pos.2 hη)
  rw [Metric.tendsto_atTop] at h_norm_tendsto
  obtain ⟨N1, hN1⟩ := h_norm_tendsto (δ * Real.sqrt η) h_eps
  refine ⟨max N1 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun N hN => ?_⟩
  have hN_norm : ‖birkhoffAverage ℝ U _root_.id N f - (P : Lp ℝ 2 ρ)‖ < δ * Real.sqrt η := by
    have := hN1 N (le_trans (le_max_left _ _) hN)
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  let g : Lp ℝ 2 ρ := birkhoffAverage ℝ U _root_.id N f - (P : Lp ℝ 2 ρ)
  have hg_sq : ∫ z, ((g : α → ℝ) z) ^ 2 ∂ρ < δ ^ 2 * η := by
    have hnorm_sq : ‖g‖ ^ 2 = ∫ z, ((g : α → ℝ) z) ^ 2 ∂ρ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun z => by simp [RCLike.inner_apply, sq])
    rw [← hnorm_sq]
    calc ‖g‖ ^ 2 < (δ * Real.sqrt η) ^ 2 := by
          exact pow_lt_pow_left₀ hN_norm (norm_nonneg g) (by norm_num)
      _ = δ ^ 2 * η := by rw [mul_pow, Real.sq_sqrt hη.le]
  let S := {z | δ < |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, A.indicator (1 : α → ℝ) (T^[k] z)) - (ρ A).toReal|}
  let S' := {z | δ ^ 2 ≤ ((g : α → ℝ) z) ^ 2}
  have h_ae_sub : ∀ᵐ z ∂ρ, z ∈ S → z ∈ S' := by
    filter_upwards [h_avg_ae N] with z hz hS
    simp only [S, S', Set.mem_setOf_eq] at hS ⊢
    change δ ^ 2 ≤ (↑(birkhoffAverage ℝ U _root_.id N f - (P : Lp ℝ 2 ρ)) : α → ℝ) z ^ 2
    rw [hz]
    have h1 : δ < |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, A.indicator (1 : α → ℝ) (T^[k] z)) - (ρ A).toReal| := hS
    have h2 : δ ^ 2 ≤ |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, A.indicator (1 : α → ℝ) (T^[k] z)) - (ρ A).toReal| ^ 2 :=
      pow_le_pow_left₀ hδ.le h1.le 2
    rwa [sq_abs] at h2
  have h_meas_le : ρ S ≤ ρ S' := measure_mono_ae h_ae_sub
  have hg_sq_int : Integrable (fun z => ((g : α → ℝ) z) ^ 2) ρ := by
    have hmem : MemLp (g : α → ℝ) 2 ρ := Lp.memLp g
    exact hmem.integrable_sq
  have h_markov : δ ^ 2 * (ρ S').toReal ≤ ∫ z, ((g : α → ℝ) z) ^ 2 ∂ρ := by
    have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun z => sq_nonneg ((g : α → ℝ) z))
      hg_sq_int (δ ^ 2)
    simpa [S', Measure.real] using h
  have h_toReal_lt : (ρ S).toReal < η := by
    have h1 : (ρ S).toReal ≤ (ρ S').toReal := ENNReal.toReal_mono (measure_ne_top ρ S') h_meas_le
    have h2 : δ ^ 2 * (ρ S).toReal < δ ^ 2 * η :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)) (lt_of_le_of_lt h_markov hg_sq)
    exact lt_of_mul_lt_mul_left h2 (sq_nonneg δ)
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ S)]
  exact ENNReal.ofReal_lt_ofReal_iff hη |>.2 h_toReal_lt

/-! ### Section 3: Word frequencies and good blocks -/

def wordCount (Q L : ℕ) (w : Fin Q → Bool) (v : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin Q =>
    ∃ hi : (i : ℕ) + L ≤ Q, ∀ j : Fin L, w ⟨(i : ℕ) + (j : ℕ), by omega⟩ = v j).card

noncomputable def wordFreq (Q L : ℕ) (w : Fin Q → Bool) (v : Fin L → Bool) : ℝ :=
  (wordCount Q L w v : ℝ) / (Q : ℝ)

lemma wordFreq_congr {Q1 Q2 L : ℕ} (hQ : Q1 = Q2) (w1 : Fin Q1 → Bool) (w2 : Fin Q2 → Bool)
    (hw : ∀ i : Fin Q1, w1 i = w2 ⟨i.1, hQ ▸ i.2⟩) (v : Fin L → Bool) :
    wordFreq Q1 L w1 v = wordFreq Q2 L w2 v := by
  subst hQ
  congr 1
  ext i
  exact hw i

def IsGoodWord (n Q : ℕ) (ν : Measure ShiftSpace) (δ : ℝ) (w : Fin Q → Bool) : Prop :=
  ∀ L ≤ n, ∀ v : Fin L → Bool, |wordFreq Q L w v - (ν (cyl L v)).toReal| ≤ δ

lemma abs_wordFreq_sub_birkhoff_le (Q L : ℕ) (hQ : 0 < Q) (x : ShiftSpace) (v : Fin L → Bool) :
    |wordFreq Q L (fun i : Fin Q => x (i : ℤ)) v -
      (Q : ℝ)⁻¹ * (∑ k ∈ Finset.range Q, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] x))| ≤
      (L : ℝ) / (Q : ℝ) := by
  classical
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  let A : Finset (Fin Q) := Finset.univ.filter fun i : Fin Q =>
    ∃ hi : (i : ℕ) + L ≤ Q, ∀ j : Fin L, x (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) = v j
  let B : Finset (Fin Q) := Finset.univ.filter fun i : Fin Q => leftShift^[(i : ℕ)] x ∈ cyl L v
  have hA_card : wordCount Q L (fun i : Fin Q => x (i : ℤ)) v = A.card := by
    simp [wordCount, A]
  have hB_sum : ∑ k ∈ Finset.range Q, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] x) =
      (B.card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] x)) Q]
    trans ∑ i : Fin Q, if leftShift^[(i : ℕ)] x ∈ cyl L v then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : leftShift^[(i : ℕ)] x ∈ cyl L v
      · rw [Set.indicator_of_mem h, Pi.one_apply, if_pos h]
      · rw [Set.indicator_of_notMem h, if_neg h]
    · simp only [Finset.sum_boole]
      rfl
  have hAB : A ⊆ B := by
    intro i hi
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨_, hw⟩ := hi
    change ∀ j : Fin L, leftShift^[(i : ℕ)] x (j : ℤ) = v j
    intro j
    rw [leftShift_iterate, add_comm, ← Nat.cast_add]
    exact hw j
  have hdiff_sub : B \ A ⊆ Finset.univ.filter fun i : Fin Q => Q < (i : ℕ) + L := by
    intro i hi
    simp only [Finset.mem_sdiff, A, B, Finset.mem_filter, Finset.mem_univ, true_and, cyl,
      Set.mem_setOf_eq] at hi ⊢
    by_contra hle
    push_neg at hle
    apply hi.2
    refine ⟨hle, fun j => ?_⟩
    have := hi.1 j
    rw [leftShift_iterate, add_comm, ← Nat.cast_add] at this
    exact this
  have hdiff_card : (B \ A).card ≤ L := by
    calc (B \ A).card
        ≤ (Finset.univ.filter fun i : Fin Q => Q < (i : ℕ) + L).card := Finset.card_le_card hdiff_sub
      _ ≤ L := by
          have h_inj : Function.Injective (fun i : {i : Fin Q // Q < (i : ℕ) + L} =>
              (⟨Q - 1 - (i.1 : ℕ), by omega⟩ : Fin L)) := by
            intro a b hab
            ext
            have := congr_arg Fin.val hab
            dsimp at this
            omega
          have h1 : (Finset.univ.filter fun i : Fin Q => Q < (i : ℕ) + L).card =
              Fintype.card {i : Fin Q // Q < (i : ℕ) + L} := by
            rw [Fintype.card_subtype]
          rw [h1]
          calc Fintype.card {i : Fin Q // Q < (i : ℕ) + L}
              ≤ Fintype.card (Fin L) := Fintype.card_le_of_injective _ h_inj
            _ = L := Fintype.card_fin L
  have hBA : (B.card : ℝ) - (A.card : ℝ) = ((B \ A).card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hAB
    have : (B \ A).card + A.card = B.card := this
    exact_mod_cast (by omega : (B.card : ℤ) - (A.card : ℤ) = ((B \ A).card : ℤ))
  rw [wordFreq, hA_card, hB_sum, div_eq_inv_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hQ_pos), div_eq_inv_mul]
  gcongr
  rw [abs_sub_comm, hBA, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hdiff_card

lemma exists_good_Q {Z : Type} [MeasurableSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ]
    {T : Z → Z} (hErg : Ergodic T ρ)
    {Φ : Z → ShiftSpace} (hΦ_meas : Measurable Φ)
    (hΦ_comm : ∀ z, Φ (T z) = leftShift (Φ z))
    (Q_prev n : ℕ) (hQ_prev : 0 < Q_prev)
    {δ ε' : ℝ} (hδ : 0 < δ) (hε' : 0 < ε') :
    ∃ m : ℕ, 2 ≤ m ∧ 2 ^ n ≤ m * Q_prev ∧
      ρ {z | ¬ IsGoodWord n (m * Q_prev) (ρ.map Φ) δ (fun i : Fin (m * Q_prev) => Φ z (i : ℤ))} <
        ENNReal.ofReal (ε' / (Q_prev : ℝ)) := by
  let ν : Measure ShiftSpace := ρ.map Φ
  have hQ_prev_pos : (0 : ℝ) < Q_prev := Nat.cast_pos.2 hQ_prev
  let idxType := Σ L : Fin (n + 1), (Fin L.1 → Bool)
  have hcard_pos : (0 : ℝ) < (Fintype.card idxType : ℝ) := by
    have : Nonempty idxType := ⟨⟨⟨0, Nat.zero_lt_succ n⟩, Fin.elim0⟩⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  let η : ℝ := (ε' / (Q_prev : ℝ)) / ((Fintype.card idxType : ℝ) + 1)
  have hη : 0 < η := div_pos (div_pos hε' hQ_prev_pos) (by linarith)
  have h_each : ∀ p : idxType, ∃ N0 : ℕ, 0 < N0 ∧ ∀ N ≥ N0,
      ρ {z | δ / 2 < |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N,
        (Φ ⁻¹' cyl p.1.1 p.2).indicator (1 : Z → ℝ) (T^[k] z)) -
        (ρ (Φ ⁻¹' cyl p.1.1 p.2)).toReal|} < ENNReal.ofReal η := by
    intro p
    exact birkhoff_tendsto_measure ρ hErg ((measurableSet_cyl p.1.1 p.2).preimage hΦ_meas)
      (half_pos hδ) hη
  choose N0 hN0_pos hN0 using h_each
  let Nmax : ℕ := Finset.univ.sup N0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 ≤ m ∧ 2 ^ n ≤ m * Q_prev ∧ Nmax ≤ m * Q_prev ∧
      (n : ℝ) / ((m * Q_prev : ℕ) : ℝ) ≤ δ / 2 := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (n : ℝ)) / δ)
    refine ⟨max (max 2 (2 ^ n)) (max Nmax K), le_trans (le_max_left _ _) (le_max_left _ _), ?_, ?_, ?_⟩
    · calc 2 ^ n ≤ max 2 (2 ^ n) := le_max_right _ _
        _ ≤ max (max 2 (2 ^ n)) (max Nmax K) := le_max_left _ _
        _ ≤ max (max 2 (2 ^ n)) (max Nmax K) * Q_prev := Nat.le_mul_of_pos_right _ hQ_prev
    · calc Nmax ≤ max Nmax K := le_max_left _ _
        _ ≤ max (max 2 (2 ^ n)) (max Nmax K) := le_max_right _ _
        _ ≤ max (max 2 (2 ^ n)) (max Nmax K) * Q_prev := Nat.le_mul_of_pos_right _ hQ_prev
    · have hQ_ge_K : (K : ℝ) ≤ ((max (max 2 (2 ^ n)) (max Nmax K) * Q_prev : ℕ) : ℝ) := by
        exact_mod_cast (calc K ≤ max Nmax K := le_max_right _ _
          _ ≤ max (max 2 (2 ^ n)) (max Nmax K) := le_max_right _ _
          _ ≤ max (max 2 (2 ^ n)) (max Nmax K) * Q_prev := Nat.le_mul_of_pos_right _ hQ_prev)
      have hQ_pos : (0 : ℝ) < ((max (max 2 (2 ^ n)) (max Nmax K) * Q_prev : ℕ) : ℝ) := by
        have : 0 < max (max 2 (2 ^ n)) (max Nmax K) * Q_prev :=
          Nat.mul_pos (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))) hQ_prev
        exact Nat.cast_pos.2 this
      rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * (n : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ).1 hK
      nlinarith
  set Q := m * Q_prev
  have hQ_pos : 0 < Q := Nat.mul_pos (by omega) hQ_prev
  refine ⟨m, hm.1, hm.2.1, ?_⟩
  have h_comm_iter : ∀ k z, Φ (T^[k] z) = leftShift^[k] (Φ z) := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hΦ_comm]
  have hsub : {z | ¬ IsGoodWord n Q ν δ (fun i : Fin Q => Φ z (i : ℤ))} ⊆
      ⋃ p : idxType, {z | δ / 2 < |(Q : ℝ)⁻¹ * (∑ k ∈ Finset.range Q,
        (Φ ⁻¹' cyl p.1.1 p.2).indicator (1 : Z → ℝ) (T^[k] z)) -
        (ρ (Φ ⁻¹' cyl p.1.1 p.2)).toReal|} := by
    intro z hz
    simp only [IsGoodWord, not_forall, not_le, Set.mem_setOf_eq] at hz
    obtain ⟨L, hL, v, hv⟩ := hz
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨⟨⟨L, Nat.lt_succ_of_le hL⟩, v⟩, ?_⟩
    have h_ind : ∀ k, (Φ ⁻¹' cyl L v).indicator (1 : Z → ℝ) (T^[k] z) =
        (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] (Φ z)) := by
      intro k
      by_cases hmem : leftShift^[k] (Φ z) ∈ cyl L v
      · have h1 : T^[k] z ∈ Φ ⁻¹' cyl L v := by simp [Set.mem_preimage, h_comm_iter, hmem]
        simp [h1, hmem]
      · have h1 : T^[k] z ∉ Φ ⁻¹' cyl L v := by simp [Set.mem_preimage, h_comm_iter, hmem]
        simp [h1, hmem]
    have h_meas_eq : ρ (Φ ⁻¹' cyl L v) = ν (cyl L v) :=
      (Measure.map_apply hΦ_meas (measurableSet_cyl L v)).symm
    have h_bd := abs_wordFreq_sub_birkhoff_le Q L hQ_pos (Φ z) v
    have h_LQ : (L : ℝ) / (Q : ℝ) ≤ δ / 2 := by
      calc (L : ℝ) / (Q : ℝ) ≤ (n : ℝ) / (Q : ℝ) := by gcongr
        _ ≤ δ / 2 := hm.2.2.2
    simp only [h_ind, h_meas_eq]
    have htri := abs_sub_le (wordFreq Q L (fun i : Fin Q => Φ z (i : ℤ)) v)
      ((Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] (Φ z)))
      (ν (cyl L v)).toReal
    linarith
  calc ρ {z | ¬ IsGoodWord n Q ν δ (fun i : Fin Q => Φ z (i : ℤ))}
      ≤ ρ (⋃ p : idxType, {z | δ / 2 < |(Q : ℝ)⁻¹ * (∑ k ∈ Finset.range Q,
          (Φ ⁻¹' cyl p.1.1 p.2).indicator (1 : Z → ℝ) (T^[k] z)) -
          (ρ (Φ ⁻¹' cyl p.1.1 p.2)).toReal|}) := measure_mono hsub
    _ ≤ ∑ p : idxType, ρ {z | δ / 2 < |(Q : ℝ)⁻¹ * (∑ k ∈ Finset.range Q,
          (Φ ⁻¹' cyl p.1.1 p.2).indicator (1 : Z → ℝ) (T^[k] z)) -
          (ρ (Φ ⁻¹' cyl p.1.1 p.2)).toReal|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : idxType, ENNReal.ofReal η := by
        refine Finset.sum_le_sum fun p _ => le_of_lt (hN0 p Q ?_)
        exact le_trans (Finset.le_sup (Finset.mem_univ p)) hm.2.2.1
    _ = (Fintype.card idxType : ℝ≥0∞) * ENNReal.ofReal η := by simp
    _ < ENNReal.ofReal (ε' / (Q_prev : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine (ENNReal.ofReal_lt_ofReal_iff (div_pos hε' hQ_prev_pos)).2 ?_
        dsimp [η]
        rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < (Fintype.card idxType : ℝ) + 1)]
        have hpos : 0 < ε' / (Q_prev : ℝ) := div_pos hε' hQ_prev_pos
        nlinarith

/-! ### Section 4: Finite cyclic extension, ergodic component, and stage induction -/

lemma ergodic_component_fin_ext {Z : Type} [MeasurableSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ]
    {T : Z → Z} (hErg : Ergodic T ρ)
    (m : ℕ) (hm : 0 < m)
    (τ : Z → Fin m → Fin m)
    (hτ_meas : Measurable (fun p : Z × Fin m => τ p.1 p.2))
    (hτ_bij : ∀ z, Function.Bijective (τ z)) :
    let T' : Z × Fin m → Z × Fin m := fun p => (T p.1, τ p.1 p.2)
    ∃ ρ' : Measure (Z × Fin m),
      IsProbabilityMeasure ρ' ∧ Ergodic T' ρ' ∧ ρ'.map Prod.fst = ρ := by
  intro T'
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let unif : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • Measure.count
  have hunif_prob : IsProbabilityMeasure unif := by
    constructor
    simp [unif, Measure.count_univ, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hm.ne') (ENNReal.natCast_ne_top m)]
  let ρ0 : Measure (Z × Fin m) := ρ.prod unif
  have hT'_meas : Measurable T' :=
    (hErg.toMeasurePreserving.measurable.comp measurable_fst).prodMk hτ_meas
  have h_prod_apply : ∀ {E : Set (Z × Fin m)}, MeasurableSet E →
      ρ0 E = ∫⁻ z, (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, E.indicator (1 : Z × Fin m → ℝ≥0∞) (z, j) ∂ρ := by
    intro E hE
    rw [Measure.prod_apply hE]
    refine lintegral_congr fun z => ?_
    simp only [unif, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _)]
    have hsum : ∑ j : Fin m, E.indicator (1 : Z × Fin m → ℝ≥0∞) (z, j) =
        ((Set.toFinite (Prod.mk z ⁻¹' E)).toFinset.card : ℝ≥0∞) := by
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [← Finset.sum_filter (p := fun j => (z, j) ∈ E)]
      have hfilt : Finset.univ.filter (fun j : Fin m => (z, j) ∈ E) =
          (Set.toFinite (Prod.mk z ⁻¹' E)).toFinset := by
        ext j; simp
      rw [hfilt]
      simp
    rw [hsum]
  have hT'_mp : MeasurePreserving T' ρ0 ρ0 := by
    refine ⟨hT'_meas, ?_⟩
    ext E hE
    rw [Measure.map_apply hT'_meas hE, h_prod_apply (hE.preimage hT'_meas), h_prod_apply hE]
    have h_inner : ∀ z, ∑ j : Fin m, (T' ⁻¹' E).indicator (1 : Z × Fin m → ℝ≥0∞) (z, j) =
        ∑ j : Fin m, E.indicator (1 : Z × Fin m → ℝ≥0∞) (T z, j) := by
      intro z
      exact Fintype.sum_bijective (τ z) (hτ_bij z) _ _ fun j => rfl
    simp_rw [h_inner]
    have hmeas_g : Measurable (fun z => (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, E.indicator (1 : Z × Fin m → ℝ≥0∞) (z, j)) := by
      refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _
      exact (measurable_const.indicator hE).comp (measurable_id.prodMk measurable_const)
    exact hErg.toMeasurePreserving.lintegral_comp hmeas_g
  have h_inv_quant : ∀ {A : Set (Z × Fin m)}, MeasurableSet A → T' ⁻¹' A = A →
      ∃ k : ℕ, k ≤ m ∧ ρ0 A = (k : ℝ≥0∞) / (m : ℝ≥0∞) ∧
        ∀ {B : Set Z}, MeasurableSet B →
          ρ0 (A ∩ (Prod.fst ⁻¹' B)) = ((k : ℝ≥0∞) / (m : ℝ≥0∞)) * ρ B := by
    intro A hA hA_inv
    let f : Z → ℕ := fun z => (Finset.univ.filter fun j : Fin m => (z, j) ∈ A).card
    have hf_meas : Measurable f := by
      have hsum_meas : Measurable (fun z => ∑ j : Fin m, ((fun z' : Z => (z', j)) ⁻¹' A).indicator (fun _ => (1 : ℕ)) z) :=
        Finset.measurable_sum _ fun j _ =>
          measurable_const.indicator (hA.preimage (measurable_id.prodMk measurable_const))
      have hfeq : f = fun z => ∑ j : Fin m, ((fun z' : Z => (z', j)) ⁻¹' A).indicator (fun _ => (1 : ℕ)) z := by
        ext z
        simp only [f, Set.indicator_apply, Set.mem_preimage, Finset.sum_boole, Nat.cast_id]
      rw [hfeq]
      exact hsum_meas
    have hf_inv : f ∘ T = f := by
      ext z
      dsimp [f]
      symm
      refine Finset.card_bij (fun j _ => τ z j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have : (z, j) ∈ T' ⁻¹' A := by rwa [hA_inv]
        exact this
      · intro j1 _ j2 _ h; exact (hτ_bij z).1 h
      · intro j hj
        obtain ⟨j0, rfl⟩ := (hτ_bij z).2 j
        refine ⟨j0, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have : (z, j0) ∈ T' ⁻¹' A := hj
        rwa [hA_inv] at this
    obtain ⟨k, hk⟩ := hErg.ae_eq_const_of_ae_eq_comp_ae hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun z => congr_fun hf_inv z)
    have hk_le : k ≤ m := by
      have h_ae_le : ∀ᵐ z ∂ρ, f z ≤ m := Eventually.of_forall fun z => by
        calc f z ≤ Fintype.card (Fin m) := Finset.card_le_univ _
          _ = m := Fintype.card_fin m
      have h_ae_k : ∀ᵐ z ∂ρ, k ≤ m := by
        filter_upwards [hk, h_ae_le] with z hz1 hz2
        simp only [Function.const] at hz1
        omega
      by_contra hgt
      have hzero : ρ Set.univ = 0 := by
        have : {z : Z | ¬ k ≤ m} = Set.univ := by ext z; simp [hgt]
        rw [← this]
        exact ae_iff.1 h_ae_k
      exact one_ne_zero (measure_univ.symm.trans hzero)
    have h_inter : ∀ {B : Set Z}, MeasurableSet B →
        ρ0 (A ∩ Prod.fst ⁻¹' B) = ((k : ℝ≥0∞) / (m : ℝ≥0∞)) * ρ B := by
      intro B hB
      rw [h_prod_apply (hA.inter (hB.preimage measurable_fst))]
      have h_ae_eq : (fun z => (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m,
          (A ∩ Prod.fst ⁻¹' B).indicator (1 : Z × Fin m → ℝ≥0∞) (z, j)) =ᵐ[ρ]
          B.indicator (fun _ => (k : ℝ≥0∞) / (m : ℝ≥0∞)) := by
        filter_upwards [hk] with z hz
        by_cases hzB : z ∈ B
        · simp only [Set.indicator_of_mem hzB, div_eq_mul_inv, mul_comm (k : ℝ≥0∞)]
          congr 1
          have hsum : ∑ j : Fin m, (A ∩ Prod.fst ⁻¹' B).indicator (1 : Z × Fin m → ℝ≥0∞) (z, j) =
              (f z : ℝ≥0∞) := by
            have : ∀ j : Fin m, (A ∩ Prod.fst ⁻¹' B).indicator (1 : Z × Fin m → ℝ≥0∞) (z, j) =
                if (z, j) ∈ A then 1 else 0 := by
              intro j
              by_cases hA' : (z, j) ∈ A
              · simp [Set.indicator, hA', hzB]
              · simp [Set.indicator, hA']
            simp_rw [this]
            simp [f]
          rw [hsum, hz]
          rfl
        · simp only [Set.indicator_of_notMem hzB]
          have : ∀ j : Fin m, (A ∩ Prod.fst ⁻¹' B).indicator (1 : Z × Fin m → ℝ≥0∞) (z, j) = 0 := by
            intro j
            have hnot : (z, j) ∉ A ∩ Prod.fst ⁻¹' B := fun h => hzB h.2
            exact Set.indicator_of_notMem hnot _
          simp [this]
      rw [lintegral_congr_ae h_ae_eq, lintegral_indicator hB, setLIntegral_const]
    refine ⟨k, hk_le, ?_, h_inter⟩
    have := h_inter MeasurableSet.univ
    simpa using this
  let P : ℕ → Prop := fun k => 0 < k ∧ ∃ A : Set (Z × Fin m),
    MeasurableSet A ∧ T' ⁻¹' A = A ∧ ρ0 A = (k : ℝ≥0∞) / (m : ℝ≥0∞)
  have hP_ex : ∃ k, P k := ⟨m, hm, Set.univ, MeasurableSet.univ, rfl, by
    rw [measure_univ, ENNReal.div_self (Nat.cast_ne_zero.2 hm.ne') (ENNReal.natCast_ne_top m)]⟩
  classical
  let k0 := Nat.find hP_ex
  have hk0 : P k0 := Nat.find_spec hP_ex
  obtain ⟨hk0_pos, A0, hA0_meas, hA0_inv, hA0_val⟩ := hk0
  have hA0_pos : ρ0 A0 ≠ 0 := by
    rw [hA0_val]
    exact ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 hk0_pos.ne', ENNReal.natCast_ne_top m⟩
  have hA0_top : ρ0 A0 ≠ ⊤ := measure_ne_top ρ0 A0
  let ρ' : Measure (Z × Fin m) := (ρ0 A0)⁻¹ • ρ0.restrict A0
  have hρ'_prob : IsProbabilityMeasure ρ' := by
    constructor
    simp [ρ', Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hA0_pos hA0_top]
  have hρ'_mp : MeasurePreserving T' ρ' ρ' := by
    refine ⟨hT'_meas, ?_⟩
    ext E hE
    rw [Measure.map_apply hT'_meas hE]
    simp only [ρ', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hE.preimage hT'_meas),
      Measure.restrict_apply hE]
    congr 1
    have hpre : T' ⁻¹' E ∩ A0 = T' ⁻¹' (E ∩ A0) := by rw [Set.preimage_inter, hA0_inv]
    rw [hpre, hT'_mp.measure_preimage (hE.inter hA0_meas).nullMeasurableSet]
  have hρ'_erg : Ergodic T' ρ' := by
    refine ⟨hρ'_mp, ⟨fun B hB hB_inv => ?_⟩⟩
    rw [eventuallyConst_set']
    have hAB_meas : MeasurableSet (A0 ∩ B) := hA0_meas.inter hB
    have hAB_inv : T' ⁻¹' (A0 ∩ B) = A0 ∩ B := by rw [Set.preimage_inter, hA0_inv, hB_inv]
    obtain ⟨k, _, hk_val, _⟩ := h_inv_quant hAB_meas hAB_inv
    by_cases hk0' : k = 0
    · left
      rw [ae_eq_empty]
      simp only [ρ', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, Set.inter_comm B A0,
        hk_val, hk0', Nat.cast_zero, ENNReal.zero_div, mul_zero]
    · have hk_ge : k0 ≤ k := Nat.find_min' hP_ex ⟨Nat.pos_of_ne_zero hk0', A0 ∩ B, hAB_meas, hAB_inv, hk_val⟩
      have hk_le : k ≤ k0 := by
        have hle : ρ0 (A0 ∩ B) ≤ ρ0 A0 := measure_mono Set.inter_subset_left
        rw [hk_val, hA0_val] at hle
        have h1 : (k : ℝ≥0∞) ≤ (k0 : ℝ≥0∞) := by
          have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
          have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
          have := mul_le_mul_right hle (m : ℝ≥0∞)
          rwa [mul_comm (m : ℝ≥0∞), ENNReal.div_mul_cancel hm_ne0 hm_top,
            mul_comm (m : ℝ≥0∞), ENNReal.div_mul_cancel hm_ne0 hm_top] at this
        exact_mod_cast h1
      have hkeq : k = k0 := le_antisymm hk_le hk_ge
      right
      rw [ae_eq_univ]
      have h_eq : ρ0 (A0 ∩ B) = ρ0 A0 := by rw [hk_val, hkeq, hA0_val]
      have h_compl : ρ0 (A0 ∩ Bᶜ) = 0 := by
        have hadd : ρ0 (A0 ∩ B) + ρ0 (A0 ∩ Bᶜ) = ρ0 A0 := by
          rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right)
            (hA0_meas.inter hB.compl)]
          congr 1
          ext p; by_cases hp : p ∈ B <;> simp [hp]
        rw [h_eq] at hadd
        exact (ENNReal.add_right_inj hA0_top).1 (by simpa using hadd)
      simp only [ρ', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB.compl,
        Set.inter_comm Bᶜ A0, h_compl, mul_zero]
  have hρ'_fst : ρ'.map Prod.fst = ρ := by
    obtain ⟨k, _, hk_val, hk_inter⟩ := h_inv_quant hA0_meas hA0_inv
    ext B hB
    rw [Measure.map_apply measurable_fst hB]
    simp only [ρ', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hB.preimage measurable_fst),
      Set.inter_comm (Prod.fst ⁻¹' B) A0, hk_inter hB, ← hk_val, ← mul_assoc,
      ENNReal.inv_mul_cancel hA0_pos hA0_top, one_mul]
  exact ⟨ρ', hρ'_prob, hρ'_erg, hρ'_fst⟩

structure Stage (μ : Measure ShiftSpace) where
  level : ℕ
  Z : Type
  mZ : MeasurableSpace Z
  T : Z → Z
  ρ : Measure Z
  hρ : IsProbabilityMeasure ρ
  hErg : Ergodic T ρ
  π : Z → ShiftSpace
  hπ_meas : Measurable π
  hπ_comm : ∀ z, π (T z) = leftShift (π z)
  hπ_map : ρ.map π = μ
  Φ : Z → ShiftSpace
  hΦ_meas : Measurable Φ
  hΦ_comm : ∀ z, Φ (T z) = leftShift (Φ z)
  Q : ℕ
  hQ : 0 < Q
  r : Z → Fin Q
  hr_meas : Measurable r
  hr_comm : ∀ z, (r (T z) : ℕ) = ((r z : ℕ) + 1) % Q
  Qs : Fin level → ℕ
  hQs_pos : ∀ j, 0 < Qs j
  hQs_ge : ∀ j, 2 ^ (j.1 + 1) ≤ Qs j
  hQs_div : ∀ j, Qs j ∣ Q
  μs : Fin level → Measure ShiftSpace
  δs : Fin level → ℝ
  hδs : ∀ j, δs j = (1 : ℝ) / (2 : ℝ) ^ (j.1 + 1)
  hgood : ∀ (j : Fin level) (z : Z) (b : ℤ),
    IsGoodWord (j.1 + 1) (Qs j) (μs j) (δs j)
      (fun i : Fin (Qs j) => Φ z (b * (Qs j : ℤ) - (((r z : ℕ) % Qs j : ℕ) : ℤ) + (i : ℤ)))
  distBound : ℝ
  hdist_nn : 0 ≤ distBound
  hdist : ρ {z | Φ z 0 ≠ π z 0} ≤ ENNReal.ofReal distBound

instance {μ : Measure ShiftSpace} (s : Stage μ) : MeasurableSpace s.Z := s.mZ

lemma Stage.lam_mp {μ : Measure ShiftSpace} (s : Stage μ) :
    MeasurePreserving (Prod.map leftShift leftShift)
      (@Measure.map _ _ s.mZ _ (fun z => (s.π z, s.Φ z)) s.ρ)
      (@Measure.map _ _ s.mZ _ (fun z => (s.π z, s.Φ z)) s.ρ) := by
  letI : MeasurableSpace s.Z := s.mZ
  refine ⟨measurable_leftShift.prodMap measurable_leftShift, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_leftShift.prodMap measurable_leftShift) hE,
    Measure.map_apply (s.hπ_meas.prodMk s.hΦ_meas)
      (hE.preimage (measurable_leftShift.prodMap measurable_leftShift)),
    Measure.map_apply (s.hπ_meas.prodMk s.hΦ_meas) hE]
  have hpre : (fun z => (s.π z, s.Φ z)) ⁻¹' (Prod.map leftShift leftShift ⁻¹' E) =
      s.T ⁻¹' ((fun z => (s.π z, s.Φ z)) ⁻¹' E) := by
    ext z; simp [s.hπ_comm, s.hΦ_comm]
  rw [hpre, s.hErg.toMeasurePreserving.measure_preimage
    (hE.preimage (s.hπ_meas.prodMk s.hΦ_meas)).nullMeasurableSet]

def stageZero (μ : Measure ShiftSpace) [IsProbabilityMeasure μ] (hμ : Ergodic leftShift μ) :
    Stage μ where
  level := 0
  Z := ShiftSpace
  mZ := inferInstance
  T := leftShift
  ρ := μ
  hρ := inferInstance
  hErg := hμ
  π := id
  hπ_meas := measurable_id
  hπ_comm := fun _ => rfl
  hπ_map := Measure.map_id
  Φ := id
  hΦ_meas := measurable_id
  hΦ_comm := fun _ => rfl
  Q := 1
  hQ := Nat.zero_lt_one
  r := fun _ => ⟨0, Nat.zero_lt_one⟩
  hr_meas := measurable_const
  hr_comm := fun _ => by simp
  Qs := Fin.elim0
  hQs_pos := fun j => Fin.elim0 j
  hQs_ge := fun j => Fin.elim0 j
  hQs_div := fun j => Fin.elim0 j
  μs := Fin.elim0
  δs := Fin.elim0
  hδs := fun j => Fin.elim0 j
  hgood := fun j => Fin.elim0 j
  distBound := 0
  hdist_nn := le_rfl
  hdist := by simp

set_option maxHeartbeats 800000 in
lemma stepStage {μ : Measure ShiftSpace} (s : Stage μ) {ε' : ℝ} (hε' : 0 < ε') (hε'1 : ε' < 1) :
    ∃ (s' : Stage μ) (hlev : s'.level = s.level + 1),
      s'.distBound = s.distBound + ε' ∧
      (∀ j : Fin s.level, s'.Qs ⟨j.1, by omega⟩ = s.Qs j ∧
        s'.μs ⟨j.1, by omega⟩ = s.μs j ∧
        s'.δs ⟨j.1, by omega⟩ = s.δs j) ∧
      s'.Qs ⟨s.level, by omega⟩ = s'.Q ∧
      s'.μs ⟨s.level, by omega⟩ = s.ρ.map s.Φ ∧
      ∀ (L : ℕ) (v : Fin L → Bool),
        |((s'.ρ.map s'.Φ) (cyl L v)).toReal - ((s.ρ.map s.Φ) (cyl L v)).toReal| ≤ (L : ℝ) * ε' := by
  letI : MeasurableSpace s.Z := s.mZ
  haveI : IsProbabilityMeasure s.ρ := s.hρ
  let n : ℕ := s.level + 1
  let δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ n
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm2, hm_pow, hbad_lt⟩ :=
    exists_good_Q s.ρ s.hErg s.hΦ_meas s.hΦ_comm s.Q n s.hQ hδ hε'
  have hm_pos : 0 < m := by omega
  let Q' : ℕ := m * s.Q
  have hQ'_pos : 0 < Q' := Nat.mul_pos hm_pos s.hQ
  let τ : s.Z → Fin m → Fin m := fun z j =>
    if (s.r z : ℕ) + 1 = s.Q then ⟨((j : ℕ) + 1) % m, Nat.mod_lt _ hm_pos⟩ else j
  have hτ_meas : Measurable (fun p : s.Z × Fin m => τ p.1 p.2) := by
    have hcond : MeasurableSet {p : s.Z × Fin m | (s.r p.1 : ℕ) + 1 = s.Q} := by
      have : {p : s.Z × Fin m | (s.r p.1 : ℕ) + 1 = s.Q} =
          (fun p : s.Z × Fin m => (s.r p.1 : ℕ) + 1) ⁻¹' {s.Q} := rfl
      rw [this]
      exact (MeasurableSet.singleton s.Q).preimage
        (((measurable_from_top (f := fun x : Fin s.Q => (x : ℕ))).comp (s.hr_meas.comp measurable_fst)).add measurable_const)
    refine Measurable.ite hcond ?_ measurable_snd
    exact (measurable_from_top (f := fun j : Fin m => (⟨((j : ℕ) + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m))).comp measurable_snd
  have hτ_bij : ∀ z, Function.Bijective (τ z) := by
    intro z
    dsimp [τ]
    split_ifs with h
    · refine ⟨fun a b hab => ?_, fun b => ?_⟩
      · ext
        have h1 : ((a : ℕ) + 1) % m = ((b : ℕ) + 1) % m := congr_arg Fin.val hab
        have ha := a.2
        have hb := b.2
        by_cases ha1 : (a : ℕ) + 1 = m <;> by_cases hb1 : (b : ℕ) + 1 = m
        · omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      · refine ⟨⟨((b : ℕ) + m - 1) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
        ext
        dsimp
        have hb := b.2
        by_cases hb0 : (b : ℕ) = 0
        · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel hm_pos, Nat.mod_self]
        · have h1 : ((b : ℕ) + m - 1) % m = (b : ℕ) - 1 := by
            have : (b : ℕ) + m - 1 = (b : ℕ) - 1 + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hb]
    · exact Function.bijective_id
  obtain ⟨ρ', hρ'_prob, hρ'_erg, hρ'_fst⟩ :=
    ergodic_component_fin_ext s.ρ s.hErg m hm_pos τ hτ_meas hτ_bij
  let T' : s.Z × Fin m → s.Z × Fin m := fun p => (s.T p.1, τ p.1 p.2)
  haveI : IsProbabilityMeasure ρ' := hρ'_prob
  let ν_prev : Measure ShiftSpace := s.ρ.map s.Φ
  let E_bad : Set (s.Z × Fin m) :=
    {p | ¬ IsGoodWord n Q' ν_prev δ (fun i : Fin Q' => s.Φ p.1 (i : ℤ))}
  have hE_bad_meas : MeasurableSet E_bad := by
    have h_word_meas : Measurable (fun p : s.Z × Fin m => fun i : Fin Q' => s.Φ p.1 (i : ℤ)) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply (i : ℤ)).comp (s.hΦ_meas.comp measurable_fst)
    exact (MeasurableSet.of_discrete (s := {w : Fin Q' → Bool | ¬ IsGoodWord n Q' ν_prev δ w})).preimage h_word_meas
  have hE_bad_lt : ρ' E_bad < ENNReal.ofReal (ε' / (s.Q : ℝ)) := by
    have hpre : E_bad = Prod.fst ⁻¹' {z | ¬ IsGoodWord n Q' ν_prev δ (fun i : Fin Q' => s.Φ z (i : ℤ))} := rfl
    have hmeas0 : MeasurableSet {z | ¬ IsGoodWord n Q' ν_prev δ (fun i : Fin Q' => s.Φ z (i : ℤ))} := by
      have hm0 : Measurable (fun z : s.Z => fun i : Fin Q' => s.Φ z (i : ℤ)) :=
        measurable_pi_lambda _ fun i => (measurable_pi_apply (i : ℤ)).comp s.hΦ_meas
      exact (MeasurableSet.of_discrete (s := {w : Fin Q' → Bool | ¬ IsGoodWord n Q' ν_prev δ w})).preimage hm0
    rw [hpre, ← Measure.map_apply measurable_fst hmeas0, hρ'_fst]
    exact hbad_lt
  let S_c : Fin m → Set (s.Z × Fin m) := fun c => {p | (s.r p.1 : ℕ) = 0 ∧ p.2 = c}
  have hSc_meas : ∀ c, MeasurableSet (S_c c) := fun c =>
    ((MeasurableSet.singleton 0).preimage (measurable_from_top.comp (s.hr_meas.comp measurable_fst))).inter
      ((MeasurableSet.singleton c).preimage measurable_snd)
  have hSc_disj : Pairwise (Function.onFun Disjoint S_c) := by
    intro c1 c2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro p h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have h_pigeon : ∃ c0 : Fin m, ρ' (S_c c0 ∩ E_bad) < ENNReal.ofReal (ε' / (Q' : ℝ)) := by
    by_contra h_all
    push_neg at h_all
    have hsum1 : ∑ c : Fin m, ρ' (S_c c ∩ E_bad) ≤ ρ' E_bad := by
      rw [← measure_biUnion_finset (fun c1 _ c2 _ hne => (hSc_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun c _ => (hSc_meas c).inter hE_bad_meas)]
      exact measure_mono (Set.iUnion₂_subset fun c _ => Set.inter_subset_right)
    have hsum2 : (m : ℝ≥0∞) * ENNReal.ofReal (ε' / (Q' : ℝ)) ≤ ∑ c : Fin m, ρ' (S_c c ∩ E_bad) := by
      calc (m : ℝ≥0∞) * ENNReal.ofReal (ε' / (Q' : ℝ))
          = ∑ _c : Fin m, ENNReal.ofReal (ε' / (Q' : ℝ)) := by simp
        _ ≤ ∑ c : Fin m, ρ' (S_c c ∩ E_bad) := Finset.sum_le_sum fun c _ => h_all c
    have hmul : (m : ℝ≥0∞) * ENNReal.ofReal (ε' / (Q' : ℝ)) = ENNReal.ofReal (ε' / (s.Q : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      congr 1
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
      simp only [Q', Nat.cast_mul]
      field_simp [hm_ne]
    rw [hmul] at hsum2
    exact not_lt_of_ge (le_trans hsum2 hsum1) hE_bad_lt
  obtain ⟨c0, hc0⟩ := h_pigeon
  let r' : s.Z × Fin m → Fin Q' := fun p =>
    ⟨(((p.2 : ℕ) + m - (c0 : ℕ)) % m) * s.Q + (s.r p.1 : ℕ), by
      have h1 : ((p.2 : ℕ) + m - (c0 : ℕ)) % m < m := Nat.mod_lt _ hm_pos
      have h2 : (s.r p.1 : ℕ) < s.Q := (s.r p.1).2
      have h3 : (((p.2 : ℕ) + m - (c0 : ℕ)) % m + 1) * s.Q ≤ m * s.Q :=
        Nat.mul_le_mul_right s.Q (Nat.succ_le_of_lt h1)
      dsimp only [Q']; nlinarith⟩
  have hr'_meas : Measurable r' := by
    have h1 : Measurable (fun p : s.Z × Fin m => (((p.2 : ℕ) + m - (c0 : ℕ)) % m) * s.Q + (s.r p.1 : ℕ)) :=
      ((measurable_from_top (f := fun j : Fin m => (((j : ℕ) + m - (c0 : ℕ)) % m) * s.Q)).comp measurable_snd).add
        ((measurable_from_top (f := fun x : Fin s.Q => (x : ℕ))).comp (s.hr_meas.comp measurable_fst))
    intro t _
    have ht : r' ⁻¹' t = ⋃ k ∈ t, r' ⁻¹' {k} := by ext p; simp
    rw [ht]
    refine MeasurableSet.biUnion (Set.to_countable t) fun k _ => ?_
    have hk : r' ⁻¹' {k} = (fun p : s.Z × Fin m => (((p.2 : ℕ) + m - (c0 : ℕ)) % m) * s.Q + (s.r p.1 : ℕ)) ⁻¹' {(k : ℕ)} := by
      ext p; simp [Fin.ext_iff, r']
    rw [hk]; exact h1 (MeasurableSet.singleton _)
  have hr'_comm : ∀ p, (r' (T' p) : ℕ) = ((r' p : ℕ) + 1) % Q' := by
    intro ⟨z, j⟩
    dsimp [r', T', τ]
    have hr_lt : (s.r z : ℕ) < s.Q := (s.r z).2
    have hjm : ((j : ℕ) + m - (c0 : ℕ)) % m < m := Nat.mod_lt _ hm_pos
    split_ifs with h
    · have hrT : (s.r (s.T z) : ℕ) = 0 := by rw [s.hr_comm, h, Nat.mod_self]
      rw [hrT, add_zero]
      have hstep : (((j : ℕ) + 1) % m + m - (c0 : ℕ)) % m = (((j : ℕ) + m - (c0 : ℕ)) % m + 1) % m := by
        have hj := j.2
        have hc := c0.2
        rw [Nat.mod_add_mod]
        by_cases hj1 : (j : ℕ) + 1 = m
        · rw [hj1, Nat.mod_self, zero_add]
          have heq : (j : ℕ) + m - (c0 : ℕ) + 1 = (m - (c0 : ℕ)) + m := by omega
          rw [heq, Nat.add_mod_right]
        · have hjlt : (j : ℕ) + 1 < m := by omega
          rw [Nat.mod_eq_of_lt hjlt]
          have heq : (j : ℕ) + 1 + m - (c0 : ℕ) = (j : ℕ) + m - (c0 : ℕ) + 1 := by omega
          rw [heq]
      rw [hstep]
      have hLHS : (((j : ℕ) + m - (c0 : ℕ)) % m + 1) % m * s.Q =
          ((((j : ℕ) + m - (c0 : ℕ)) % m + 1) * s.Q) % (m * s.Q) := by
        rw [Nat.mul_mod_mul_right]
      rw [hLHS]
      congr 1
      nlinarith
    · have hrT : (s.r (s.T z) : ℕ) = (s.r z : ℕ) + 1 := by
        rw [s.hr_comm, Nat.mod_eq_of_lt (by omega)]
      rw [hrT]
      have hlt : ((j : ℕ) + m - (c0 : ℕ)) % m * s.Q + ((s.r z : ℕ) + 1) < m * s.Q := by
        have h3 : (((j : ℕ) + m - (c0 : ℕ)) % m + 1) * s.Q ≤ m * s.Q :=
          Nat.mul_le_mul_right s.Q (Nat.succ_le_of_lt hjm)
        rw [Nat.add_mul, one_mul] at h3
        omega
      rw [← add_assoc]
      exact (Nat.mod_eq_of_lt (by simpa [Q', add_assoc] using hlt)).symm
  have hr'_iter : ∀ (t : ℕ) (p : s.Z × Fin m), (r' (T'^[t] p) : ℕ) = ((r' p : ℕ) + t) % Q' := by
    intro t
    induction t with
    | zero => intro p; simp [Nat.mod_eq_of_lt (r' p).2]
    | succ t ih =>
      intro p
      rw [Function.iterate_succ_apply', hr'_comm, ih, Nat.mod_add_mod, add_assoc]
  have hr'_zero_iff : ∀ p, (r' p : ℕ) = 0 ↔ p ∈ S_c c0 := by
    intro ⟨z, j⟩
    simp only [r', S_c, Set.mem_setOf_eq]
    have h1 : (s.r z : ℕ) < s.Q := (s.r z).2
    constructor
    · intro h
      have hrz : (s.r z : ℕ) = 0 := by omega
      have hj0 : ((j : ℕ) + m - (c0 : ℕ)) % m = 0 := by
        have hmul : ((j : ℕ) + m - (c0 : ℕ)) % m * s.Q = 0 := by omega
        exact (Nat.mul_eq_zero.1 hmul).resolve_right s.hQ.ne'
      exact ⟨hrz, by
        ext
        have hj := j.2
        have hc := c0.2
        by_cases hlt : (j : ℕ) < (c0 : ℕ)
        · rw [Nat.mod_eq_of_lt (by omega)] at hj0; omega
        · have heq : (j : ℕ) + m - (c0 : ℕ) = ((j : ℕ) - (c0 : ℕ)) + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hj0; omega⟩
    · rintro ⟨hrz, hj⟩
      rw [hrz, hj]
      have : ((c0 : ℕ) + m - (c0 : ℕ)) % m = 0 := by
        rw [Nat.add_sub_cancel_left, Nat.mod_self]
      simp [this]
  have hr'_zero_meas : ρ' {p | (r' p : ℕ) = 0} = (Q' : ℝ≥0∞)⁻¹ := by
    have h_eq_t : ∀ t : Fin Q', ρ' {p | (r' p : ℕ) = (t : ℕ)} = ρ' {p | (r' p : ℕ) = 0} := by
      intro t
      have hpre : T'^[(t : ℕ)] ⁻¹' {p | (r' p : ℕ) = (t : ℕ)} = {p | (r' p : ℕ) = 0} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_setOf_eq, hr'_iter]
        have hp_lt := (r' p).2
        have ht_lt := t.2
        by_cases hsum : (r' p : ℕ) + (t : ℕ) < Q'
        · rw [Nat.mod_eq_of_lt hsum]; omega
        · have hmod : ((r' p : ℕ) + (t : ℕ)) % Q' = (r' p : ℕ) + (t : ℕ) - Q' := by
            have heq : (r' p : ℕ) + (t : ℕ) = ((r' p : ℕ) + (t : ℕ) - Q') + Q' := by omega
            nth_rw 1 [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
      have hmeas_t : MeasurableSet {p | (r' p : ℕ) = (t : ℕ)} :=
        (MeasurableSet.singleton (t : ℕ)).preimage ((measurable_from_top (f := fun x : Fin Q' => (x : ℕ))).comp hr'_meas)
      rw [← (hρ'_erg.toMeasurePreserving.iterate (t : ℕ)).measure_preimage hmeas_t.nullMeasurableSet, hpre]
    have h_univ : (Set.univ : Set (s.Z × Fin m)) = ⋃ t ∈ (Finset.univ : Finset (Fin Q')), {p | (r' p : ℕ) = (t : ℕ)} := by
      ext p; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_setOf_eq, true_iff]
      exact ⟨r' p, rfl⟩
    have h_sum : ∑ t : Fin Q', ρ' {p | (r' p : ℕ) = (t : ℕ)} = 1 := by
      rw [← measure_biUnion_finset, ← h_univ, measure_univ]
      · intro t1 _ t2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro p h1 h2
        exact hne (Fin.ext (h1.symm.trans h2))
      · intro t _
        exact (MeasurableSet.singleton (t : ℕ)).preimage ((measurable_from_top (f := fun x : Fin Q' => (x : ℕ))).comp hr'_meas)
    simp_rw [h_eq_t] at h_sum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_sum
    have hQ'_ne0 : (Q' : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hQ'_pos.ne'
    have hQ'_top : (Q' : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Q'
    calc ρ' {p | (r' p : ℕ) = 0}
        = (Q' : ℝ≥0∞)⁻¹ * ((Q' : ℝ≥0∞) * ρ' {p | (r' p : ℕ) = 0}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hQ'_ne0 hQ'_top, one_mul]
      _ = (Q' : ℝ≥0∞)⁻¹ := by rw [h_sum, mul_one]
  have h_good_ex : ∃ pstar : s.Z × Fin m, (r' pstar : ℕ) = 0 ∧ pstar ∉ E_bad := by
    by_contra hno
    push_neg at hno
    have hsub : {p | (r' p : ℕ) = 0} ⊆ S_c c0 ∩ E_bad := fun p hp =>
      ⟨(hr'_zero_iff p).1 hp, hno p hp⟩
    have hle : (Q' : ℝ≥0∞)⁻¹ ≤ ρ' (S_c c0 ∩ E_bad) := by
      rw [← hr'_zero_meas]; exact measure_mono hsub
    have hlt : (Q' : ℝ≥0∞)⁻¹ < ENNReal.ofReal (ε' / (Q' : ℝ)) := lt_of_le_of_lt hle hc0
    have hge : ENNReal.ofReal (ε' / (Q' : ℝ)) ≤ (Q' : ℝ≥0∞)⁻¹ := by
      have h1 : ε' / (Q' : ℝ) ≤ 1 / (Q' : ℝ) := by gcongr
      calc ENNReal.ofReal (ε' / (Q' : ℝ))
          ≤ ENNReal.ofReal (1 / (Q' : ℝ)) := ENNReal.ofReal_le_ofReal h1
        _ = (Q' : ℝ≥0∞)⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hQ'_pos), ENNReal.ofReal_natCast]
    exact not_lt_of_ge hge hlt
  obtain ⟨pstar, hpstar_r, hpstar_good⟩ := h_good_ex
  let B_n : Fin Q' → Bool := fun i => s.Φ pstar.1 (i : ℤ)
  have hBn_good : IsGoodWord n Q' ν_prev δ B_n := by
    simpa [E_bad, B_n] using hpstar_good
  let blkStart : (s.Z × Fin m) → ℤ → ℤ := fun p k =>
    k - (k + (r' p : ℤ)) % (Q' : ℤ)
  let blkOff : (s.Z × Fin m) → ℤ → Fin Q' := fun p k =>
    ⟨((k + (r' p : ℤ)) % (Q' : ℤ)).toNat, by
      have h1 : 0 ≤ (k + (r' p : ℤ)) % (Q' : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.2 hQ'_pos.ne')
      have h2 : (k + (r' p : ℤ)) % (Q' : ℤ) < (Q' : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.2 hQ'_pos)
      omega⟩
  let blkWord : (s.Z × Fin m) → ℤ → (Fin Q' → Bool) := fun p k i =>
    s.Φ p.1 (blkStart p k + (i : ℤ))
  classical
  let Φ' : (s.Z × Fin m) → ShiftSpace := fun p k =>
    if IsGoodWord n Q' ν_prev δ (blkWord p k) then s.Φ p.1 k else B_n (blkOff p k)
  have hblk_off_comm : ∀ p k, blkOff (T' p) k = blkOff p (k + 1) := by
    intro p k
    ext
    dsimp [blkOff]
    have h1 : (k + (r' (T' p) : ℤ)) % (Q' : ℤ) = (k + 1 + (r' p : ℤ)) % (Q' : ℤ) := by
      have hr1 : (r' (T' p) : ℤ) = ((r' p : ℤ) + 1) % (Q' : ℤ) := by exact_mod_cast hr'_comm p
      rw [hr1, Int.add_emod_emod, show k + ((r' p : ℤ) + 1) = k + 1 + (r' p : ℤ) by ring]
    rw [h1]
  have hblk_start_comm : ∀ p k, blkStart (T' p) k = blkStart p (k + 1) - 1 := by
    intro p k
    dsimp [blkStart]
    have h1 : (k + (r' (T' p) : ℤ)) % (Q' : ℤ) = (k + 1 + (r' p : ℤ)) % (Q' : ℤ) := by
      have hr1 : (r' (T' p) : ℤ) = ((r' p : ℤ) + 1) % (Q' : ℤ) := by exact_mod_cast hr'_comm p
      rw [hr1, Int.add_emod_emod, show k + ((r' p : ℤ) + 1) = k + 1 + (r' p : ℤ) by ring]
    rw [h1]; ring
  have hblk_word_comm : ∀ p k, blkWord (T' p) k = blkWord p (k + 1) := by
    intro p k
    ext i
    dsimp [blkWord, T']
    rw [s.hΦ_comm, leftShift, hblk_start_comm]
    congr 1; ring
  have hΦ'_comm : ∀ p, Φ' (T' p) = leftShift (Φ' p) := by
    intro p
    ext k
    dsimp [Φ', leftShift]
    rw [hblk_word_comm, hblk_off_comm]
    split_ifs
    · exact congr_fun (s.hΦ_comm p.1) k
    · rfl
  have hΦ'_meas : Measurable Φ' := by
    refine measurable_pi_lambda _ fun k => ?_
    have h_off_meas : Measurable (fun p : s.Z × Fin m => blkOff p k) :=
      (measurable_from_top (f := fun r0 : Fin Q' =>
        (⟨((k + (r0 : ℤ)) % (Q' : ℤ)).toNat, by
          have h1 : 0 ≤ (k + (r0 : ℤ)) % (Q' : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.2 hQ'_pos.ne')
          have h2 : (k + (r0 : ℤ)) % (Q' : ℤ) < (Q' : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.2 hQ'_pos)
          omega⟩ : Fin Q'))).comp hr'_meas
    have h_word_meas : Measurable (fun p : s.Z × Fin m => blkWord p k) := by
      refine measurable_pi_lambda _ fun i => ?_
      intro t _
      have ht : (fun p : s.Z × Fin m => blkWord p k i) ⁻¹' t =
          ⋃ b ∈ t, (fun p : s.Z × Fin m => blkWord p k i) ⁻¹' {b} := by ext p; simp
      rw [ht]
      refine MeasurableSet.biUnion (Set.to_countable t) fun b _ => ?_
      have hdecomp : (fun p : s.Z × Fin m => blkWord p k i) ⁻¹' {b} =
          ⋃ r0 : Fin Q', {p | r' p = r0} ∩ {p | s.Φ p.1 (k - (k + (r0 : ℤ)) % (Q' : ℤ) + (i : ℤ)) = b} := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, blkWord, blkStart,
          Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨r' p, rfl, h⟩, fun ⟨r0, hr0, h⟩ => by rwa [hr0]⟩
      rw [hdecomp]
      exact MeasurableSet.iUnion fun r0 =>
        ((MeasurableSet.singleton r0).preimage hr'_meas).inter
          ((MeasurableSet.singleton b).preimage ((measurable_pi_apply _).comp (s.hΦ_meas.comp measurable_fst)))
    have h_good_set : MeasurableSet {p : s.Z × Fin m | IsGoodWord n Q' ν_prev δ (blkWord p k)} :=
      (MeasurableSet.of_discrete (s := {w : Fin Q' → Bool | IsGoodWord n Q' ν_prev δ w})).preimage h_word_meas
    exact Measurable.ite h_good_set
      ((measurable_pi_apply k).comp (s.hΦ_meas.comp measurable_fst))
      ((measurable_from_top (f := B_n)).comp h_off_meas)
  have hdiff_lt : ρ' {p | Φ' p 0 ≠ s.Φ p.1 0} < ENNReal.ofReal ε' := by
    let F : Set (s.Z × Fin m) := {p | ¬ IsGoodWord n Q' ν_prev δ (blkWord p 0)}
    have hsub : {p | Φ' p 0 ≠ s.Φ p.1 0} ⊆ F := by
      intro p hp
      simp only [F, Set.mem_setOf_eq]
      intro hgood
      apply hp
      simp [Φ', hgood]
    have hF_meas : MeasurableSet F := by
      have h_word0_meas : Measurable (fun p : s.Z × Fin m => blkWord p 0) := by
        refine measurable_pi_lambda _ fun i => ?_
        intro t _
        have ht : (fun p : s.Z × Fin m => blkWord p 0 i) ⁻¹' t =
            ⋃ b ∈ t, (fun p : s.Z × Fin m => blkWord p 0 i) ⁻¹' {b} := by ext p; simp
        rw [ht]
        refine MeasurableSet.biUnion (Set.to_countable t) fun b _ => ?_
        have hdecomp : (fun p : s.Z × Fin m => blkWord p 0 i) ⁻¹' {b} =
            ⋃ r0 : Fin Q', {p | r' p = r0} ∩ {p | s.Φ p.1 (0 - (0 + (r0 : ℤ)) % (Q' : ℤ) + (i : ℤ)) = b} := by
          ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, blkWord, blkStart,
            Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun h => ⟨r' p, rfl, h⟩, fun ⟨r0, hr0, h⟩ => by rwa [hr0]⟩
        rw [hdecomp]
        exact MeasurableSet.iUnion fun r0 =>
          ((MeasurableSet.singleton r0).preimage hr'_meas).inter
            ((MeasurableSet.singleton b).preimage ((measurable_pi_apply _).comp (s.hΦ_meas.comp measurable_fst)))
      exact (MeasurableSet.of_discrete (s := {w : Fin Q' → Bool | ¬ IsGoodWord n Q' ν_prev δ w})).preimage h_word0_meas
    have hF_eq_t : ∀ t : Fin Q', ρ' (F ∩ {p | (r' p : ℕ) = (t : ℕ)}) = ρ' (F ∩ {p | (r' p : ℕ) = 0}) := by
      intro t
      have hpre : T'^[(t : ℕ)] ⁻¹' (F ∩ {p | (r' p : ℕ) = (t : ℕ)}) = F ∩ {p | (r' p : ℕ) = 0} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, hr'_iter]
        have hp_lt := (r' p).2
        have ht_lt := t.2
        have hr_iff : ((r' p : ℕ) + (t : ℕ)) % Q' = (t : ℕ) ↔ (r' p : ℕ) = 0 := by
          by_cases hsum : (r' p : ℕ) + (t : ℕ) < Q'
          · rw [Nat.mod_eq_of_lt hsum]; omega
          · have hmod : ((r' p : ℕ) + (t : ℕ)) % Q' = (r' p : ℕ) + (t : ℕ) - Q' := by
              have heq : (r' p : ℕ) + (t : ℕ) = ((r' p : ℕ) + (t : ℕ) - Q') + Q' := by omega
              nth_rw 1 [heq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
        rw [hr_iff]
        refine and_congr_left fun hr0 => ?_
        have hw : blkWord (T'^[(t : ℕ)] p) 0 = blkWord p 0 := by
          have hiter_w : ∀ (k : ℕ) (q : s.Z × Fin m), blkWord (T'^[k] q) 0 = blkWord q (k : ℤ) := by
            intro k
            induction k with
            | zero => intro q; simp
            | succ k ih =>
              intro q
              rw [Function.iterate_succ_apply, ih, hblk_word_comm, Nat.cast_succ]
          rw [hiter_w]
          ext i
          dsimp [blkWord, blkStart]
          rw [hr0]
          have hmod0 : ((0 : ℤ) + (0 : ℕ)) % (Q' : ℤ) = 0 := by simp
          have hmodt : ((t : ℤ) + (0 : ℕ)) % (Q' : ℤ) = (t : ℤ) := by
            simp [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.2 ht_lt)]
          rw [hmod0, hmodt]
          simp
        simp [F, hw]
      have hmeas_t : MeasurableSet (F ∩ {p | (r' p : ℕ) = (t : ℕ)}) :=
        hF_meas.inter ((MeasurableSet.singleton (t : ℕ)).preimage ((measurable_from_top (f := fun x : Fin Q' => (x : ℕ))).comp hr'_meas))
      rw [← (hρ'_erg.toMeasurePreserving.iterate (t : ℕ)).measure_preimage hmeas_t.nullMeasurableSet, hpre]
    have hF_decomp : F = ⋃ t ∈ (Finset.univ : Finset (Fin Q')), F ∩ {p | (r' p : ℕ) = (t : ℕ)} := by
      ext p; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨r' p, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    have hF_val : ρ' F = (Q' : ℝ≥0∞) * ρ' (F ∩ {p | (r' p : ℕ) = 0}) := by
      nth_rw 1 [hF_decomp]
      rw [measure_biUnion_finset]
      · simp_rw [hF_eq_t]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · intro t1 _ t2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro p h1 h2
        exact hne (Fin.ext (h1.2.symm.trans h2.2))
      · intro t _
        exact hF_meas.inter ((MeasurableSet.singleton (t : ℕ)).preimage ((measurable_from_top (f := fun x : Fin Q' => (x : ℕ))).comp hr'_meas))
    have hF0_eq : F ∩ {p | (r' p : ℕ) = 0} = S_c c0 ∩ E_bad := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hr'_zero_iff, F, E_bad]
      rw [and_comm]
      refine and_congr_right fun hp => ?_
      have hr0 : (r' p : ℕ) = 0 := (hr'_zero_iff p).2 hp
      have hw : blkWord p 0 = fun i : Fin Q' => s.Φ p.1 (i : ℤ) := by
        ext i; dsimp [blkWord, blkStart]; rw [hr0]; simp
      rw [hw]
    calc ρ' {p | Φ' p 0 ≠ s.Φ p.1 0}
        ≤ ρ' F := measure_mono hsub
      _ = (Q' : ℝ≥0∞) * ρ' (S_c c0 ∩ E_bad) := by rw [hF_val, hF0_eq]
      _ < (Q' : ℝ≥0∞) * ENNReal.ofReal (ε' / (Q' : ℝ)) :=
          ENNReal.mul_lt_mul_right (Nat.cast_ne_zero.2 hQ'_pos.ne') (ENNReal.natCast_ne_top Q') hc0
      _ = ENNReal.ofReal ε' := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg Q'),
            mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hQ'_pos.ne')]
  have h_dist_new : ρ' {p | Φ' p 0 ≠ s.π p.1 0} ≤ ENNReal.ofReal (s.distBound + ε') := by
    have hsub : {p : s.Z × Fin m | Φ' p 0 ≠ s.π p.1 0} ⊆
        {p | Φ' p 0 ≠ s.Φ p.1 0} ∪ {p | s.Φ p.1 0 ≠ s.π p.1 0} := by
      intro p hp
      by_cases h1 : Φ' p 0 = s.Φ p.1 0
      · right; exact fun h => hp (h1.trans h)
      · left; exact h1
    have hmeas2 : MeasurableSet {z : s.Z | s.Φ z 0 ≠ s.π z 0} := by
      have : {z : s.Z | s.Φ z 0 ≠ s.π z 0} =
          (fun z => (s.Φ z 0, s.π z 0)) ⁻¹' {q : Bool × Bool | q.1 ≠ q.2} := rfl
      rw [this]
      exact (MeasurableSet.of_discrete).preimage
        (((measurable_pi_apply 0).comp s.hΦ_meas).prodMk ((measurable_pi_apply 0).comp s.hπ_meas))
    have h2 : ρ' {p | s.Φ p.1 0 ≠ s.π p.1 0} = s.ρ {z | s.Φ z 0 ≠ s.π z 0} := by
      have : {p : s.Z × Fin m | s.Φ p.1 0 ≠ s.π p.1 0} = Prod.fst ⁻¹' {z | s.Φ z 0 ≠ s.π z 0} := rfl
      rw [this, ← Measure.map_apply measurable_fst hmeas2, hρ'_fst]
    calc ρ' {p | Φ' p 0 ≠ s.π p.1 0}
        ≤ ρ' {p | Φ' p 0 ≠ s.Φ p.1 0} + ρ' {p | s.Φ p.1 0 ≠ s.π p.1 0} :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ε' + ENNReal.ofReal s.distBound := by
          rw [h2]; exact add_le_add hdiff_lt.le s.hdist
      _ = ENNReal.ofReal (s.distBound + ε') := by
          rw [add_comm, ← ENNReal.ofReal_add s.hdist_nn hε'.le]
  -- Wait: use ENNReal.ofReal_add_le so we do not even need 0 ≤ s.distBound!
  -- Actually let us prove 0 ≤ s.distBound or use a clean calculation.
  -- Let us define Qs', μs', δs' cleanly:
  let Qs' : Fin (s.level + 1) → ℕ := Fin.snoc s.Qs Q'
  let μs' : Fin (s.level + 1) → Measure ShiftSpace := Fin.snoc s.μs ν_prev
  let δs' : Fin (s.level + 1) → ℝ := Fin.snoc s.δs δ
  have hr'_mod_Q : ∀ p, (r' p : ℕ) % s.Q = (s.r p.1 : ℕ) := by
    intro p
    dsimp [r']
    rw [Nat.mul_add_mod_of_lt (s.r p.1).2]
  have hgood' : ∀ (j : Fin (s.level + 1)) (p : s.Z × Fin m) (b : ℤ),
      IsGoodWord (j.1 + 1) (Qs' j) (μs' j) (δs' j)
        (fun i : Fin (Qs' j) => Φ' p (b * (Qs' j : ℤ) - (((r' p : ℕ) % Qs' j : ℕ) : ℤ) + (i : ℤ))) := by
    intro j p b
    refine Fin.lastCases ?_ (fun j0 => ?_) j
    · simp only [Fin.val_last, Qs', μs', δs', Fin.snoc_last]
      have hmod : (r' p : ℕ) % Q' = (r' p : ℕ) := Nat.mod_eq_of_lt (r' p).2
      simp_rw [hmod]
      have hstart : ∀ i : Fin Q', blkStart p (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ)) =
          b * (Q' : ℤ) - (r' p : ℤ) := by
        intro i
        dsimp [blkStart]
        have h1 : (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ) + (r' p : ℤ)) % (Q' : ℤ) = (i : ℤ) := by
          have : b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ) + (r' p : ℤ) = (i : ℤ) + (Q' : ℤ) * b := by ring
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.2 i.2)]
        rw [h1]; ring
      have hoff : ∀ i : Fin Q', blkOff p (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ)) = i := by
        intro i
        ext
        dsimp [blkOff]
        have h1 : (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ) + (r' p : ℤ)) % (Q' : ℤ) = (i : ℤ) := by
          have : b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ) + (r' p : ℤ) = (i : ℤ) + (Q' : ℤ) * b := by ring
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.2 i.2)]
        rw [h1, Int.toNat_natCast]
      have hword_const : ∀ i : Fin Q', blkWord p (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ)) =
          fun l : Fin Q' => s.Φ p.1 (b * (Q' : ℤ) - (r' p : ℤ) + (l : ℤ)) := by
        intro i; ext l; dsimp [blkWord]; rw [hstart i]
      have hsnoc_last : Qs' (Fin.last s.level) = Q' := by simp [Qs']
      by_cases hgw : IsGoodWord n Q' ν_prev δ (fun l : Fin Q' => s.Φ p.1 (b * (Q' : ℤ) - (r' p : ℤ) + (l : ℤ)))
      · have heq : (fun i : Fin Q' => Φ' p (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ))) =
            fun l : Fin Q' => s.Φ p.1 (b * (Q' : ℤ) - (r' p : ℤ) + (l : ℤ)) := by
          ext i; dsimp [Φ']; rw [hword_const i, if_pos hgw]
        intro L hL v
        have h1 := hgw L hL v
        have hwf := wordFreq_congr hsnoc_last
          (fun i : Fin (Qs' (Fin.last s.level)) => Φ' p (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ)))
          (fun l : Fin Q' => s.Φ p.1 (b * (Q' : ℤ) - (r' p : ℤ) + (l : ℤ)))
          (fun i => congr_fun heq ⟨i.1, hsnoc_last ▸ i.2⟩) v
        rw [hwf]; exact h1
      · have heq : (fun i : Fin Q' => Φ' p (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ))) = B_n := by
          ext i; dsimp [Φ']; rw [hword_const i, if_neg hgw, hoff i]
        intro L hL v
        have h1 := hBn_good L hL v
        have hwf := wordFreq_congr hsnoc_last
          (fun i : Fin (Qs' (Fin.last s.level)) => Φ' p (b * (Q' : ℤ) - (r' p : ℤ) + (i : ℤ)))
          B_n
          (fun i => congr_fun heq ⟨i.1, hsnoc_last ▸ i.2⟩) v
        rw [hwf]; exact h1
    · simp only [Fin.val_castSucc, Qs', μs', δs', Fin.snoc_castSucc]
      set qj := s.Qs j0
      have hqj_pos : 0 < qj := s.hQs_pos j0
      have hqj_div_Q : qj ∣ s.Q := s.hQs_div j0
      have hqj_div_Q' : qj ∣ Q' := dvd_mul_of_dvd_right hqj_div_Q m
      obtain ⟨d, hd⟩ := hqj_div_Q'
      have hd_pos : 0 < d := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hd; omega
      have hr_mod : (r' p : ℕ) % qj = (s.r p.1 : ℕ) % qj := by
        rw [← hr'_mod_Q p, Nat.mod_mod_of_dvd _ hqj_div_Q]
      let x0 : ℤ := b * (qj : ℤ) - ((r' p : ℕ) % qj : ℤ)
      let B0 : ℤ := (x0 + (r' p : ℤ)) / (Q' : ℤ)
      let rem : ℤ := (x0 + (r' p : ℤ)) % (Q' : ℤ)
      have hqj_div_rem : (qj : ℤ) ∣ rem := by
        have h1 : (qj : ℤ) ∣ x0 + (r' p : ℤ) := by
          dsimp [x0]
          have hdiv1 : (qj : ℤ) ∣ (r' p : ℤ) - ((r' p : ℕ) % qj : ℤ) := by
            have : (r' p : ℕ) = qj * ((r' p : ℕ) / qj) + (r' p : ℕ) % qj := (Nat.div_add_mod _ _).symm
            refine ⟨((r' p : ℕ) / qj : ℕ), ?_⟩
            omega
          have h2 : b * (qj : ℤ) - ((r' p : ℕ) % qj : ℤ) + (r' p : ℤ) =
              (qj : ℤ) * b + ((r' p : ℤ) - ((r' p : ℕ) % qj : ℤ)) := by ring
          rw [h2]
          exact dvd_add (dvd_mul_right _ _) hdiv1
        have h2 : (qj : ℤ) ∣ (Q' : ℤ) := ⟨(d : ℤ), by exact_mod_cast hd⟩
        have h3 : rem = (x0 + (r' p : ℤ)) - (Q' : ℤ) * B0 := by
          dsimp [rem, B0]; linarith [Int.mul_ediv_add_emod (x0 + (r' p : ℤ)) (Q' : ℤ)]
        rw [h3]
        exact dvd_sub h1 (dvd_mul_of_dvd_left h2 B0)
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (Nat.cast_ne_zero.2 hQ'_pos.ne')
      have hrem_lt : rem < (Q' : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.2 hQ'_pos)
      obtain ⟨b_off, hb_off⟩ := hqj_div_rem
      have hrem_add_le : rem + (qj : ℤ) ≤ (Q' : ℤ) := by
        have hQ'_eq : (Q' : ℤ) = (qj : ℤ) * (d : ℤ) := by exact_mod_cast hd
        rw [hb_off, hQ'_eq] at hrem_lt ⊢
        have : b_off < (d : ℤ) := by nlinarith
        nlinarith
      have hstart_eq : ∀ i : Fin qj, blkStart p (x0 + (i : ℤ)) = x0 - rem := by
        intro i
        dsimp [blkStart]
        have hmod : (x0 + (i : ℤ) + (r' p : ℤ)) % (Q' : ℤ) = rem + (i : ℤ) := by
          have h1 : x0 + (i : ℤ) + (r' p : ℤ) = (Q' : ℤ) * B0 + (rem + (i : ℤ)) := by
            have := Int.mul_ediv_add_emod (x0 + (r' p : ℤ)) (Q' : ℤ)
            dsimp [B0, rem]; linarith
          rw [h1, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by have := i.2; omega)]
        rw [hmod]; ring
      have hoff_eq : ∀ i : Fin qj, (blkOff p (x0 + (i : ℤ)) : ℕ) = rem.toNat + (i : ℕ) := by
        intro i
        dsimp [blkOff]
        have hmod : (x0 + (i : ℤ) + (r' p : ℤ)) % (Q' : ℤ) = rem + (i : ℤ) := by
          have h1 : x0 + (i : ℤ) + (r' p : ℤ) = (Q' : ℤ) * B0 + (rem + (i : ℤ)) := by
            have := Int.mul_ediv_add_emod (x0 + (r' p : ℤ)) (Q' : ℤ)
            dsimp [B0, rem]; linarith
          rw [h1, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by have := i.2; omega)]
        rw [hmod]
        omega
      have hword_const : ∀ i : Fin qj, blkWord p (x0 + (i : ℤ)) =
          fun l : Fin Q' => s.Φ p.1 (x0 - rem + (l : ℤ)) := by
        intro i; ext l; dsimp [blkWord]; rw [hstart_eq i]
      have hsnoc_cast : Qs' j0.castSucc = qj := by simp [Qs', qj]
      by_cases hgw : IsGoodWord n Q' ν_prev δ (fun l : Fin Q' => s.Φ p.1 (x0 - rem + (l : ℤ)))
      · have heq : (fun i : Fin qj => Φ' p (b * (qj : ℤ) - (((r' p : ℕ) % qj : ℕ) : ℤ) + (i : ℤ))) =
            fun i : Fin qj => s.Φ p.1 (b * (qj : ℤ) - (((s.r p.1 : ℕ) % qj : ℕ) : ℤ) + (i : ℤ)) := by
          ext i
          change Φ' p (x0 + (i : ℤ)) = _
          dsimp [Φ']
          rw [hword_const i, if_pos hgw]
          dsimp only [x0]
          have hr_mod_z : ((r' p : ℕ) : ℤ) % (qj : ℤ) = ((s.r p.1 : ℕ) : ℤ) % (qj : ℤ) := by exact_mod_cast hr_mod
          rw [hr_mod_z]
        intro L hL v
        have h1 := s.hgood j0 p.1 b L hL v
        have hwf := wordFreq_congr hsnoc_cast
          (fun i : Fin (Qs' j0.castSucc) => Φ' p (b * (qj : ℤ) - (((r' p : ℕ) % qj : ℕ) : ℤ) + (i : ℤ)))
          (fun i : Fin qj => s.Φ p.1 (b * (qj : ℤ) - (((s.r p.1 : ℕ) % qj : ℕ) : ℤ) + (i : ℤ)))
          (fun i => congr_fun heq ⟨i.1, hsnoc_cast ▸ i.2⟩) v
        rw [hwf]; exact h1
      · have hpstar_r_mod : (s.r pstar.1 : ℕ) % qj = 0 := by
          rw [← hr'_mod_Q pstar, hpstar_r]; simp
        have heq : (fun i : Fin qj => Φ' p (b * (qj : ℤ) - (((r' p : ℕ) % qj : ℕ) : ℤ) + (i : ℤ))) =
            fun i : Fin qj => s.Φ pstar.1 (b_off * (qj : ℤ) - (((s.r pstar.1 : ℕ) % qj : ℕ) : ℤ) + (i : ℤ)) := by
          ext i
          change Φ' p (x0 + (i : ℤ)) = _
          dsimp [Φ', B_n]
          rw [hword_const i, if_neg hgw, hoff_eq i]
          congr 1
          have hpstar_z : ((s.r pstar.1 : ℕ) : ℤ) % (qj : ℤ) = 0 := by exact_mod_cast hpstar_r_mod
          rw [hpstar_z]
          push_cast
          rw [Int.toNat_of_nonneg hrem_nn, hb_off]
          ring
        intro L hL v
        have h1 := s.hgood j0 pstar.1 b_off L hL v
        have hwf := wordFreq_congr hsnoc_cast
          (fun i : Fin (Qs' j0.castSucc) => Φ' p (b * (qj : ℤ) - (((r' p : ℕ) % qj : ℕ) : ℤ) + (i : ℤ)))
          (fun i : Fin qj => s.Φ pstar.1 (b_off * (qj : ℤ) - (((s.r pstar.1 : ℕ) % qj : ℕ) : ℤ) + (i : ℤ)))
          (fun i => congr_fun heq ⟨i.1, hsnoc_cast ▸ i.2⟩) v
        rw [hwf]; exact h1
  -- Now prove the single-step cylinder distance bound
  have h_cyl_step : ∀ (L : ℕ) (v : Fin L → Bool),
      |((ρ'.map Φ') (cyl L v)).toReal - ((s.ρ.map s.Φ) (cyl L v)).toReal| ≤ (L : ℝ) * ε' := by
    intro L v
    have h1 : (ρ'.map Φ') (cyl L v) = ρ' (Φ' ⁻¹' cyl L v) :=
      Measure.map_apply hΦ'_meas (measurableSet_cyl L v)
    have h2 : (s.ρ.map s.Φ) (cyl L v) = ρ' ((s.Φ ∘ Prod.fst) ⁻¹' cyl L v) := by
      rw [Measure.map_apply s.hΦ_meas (measurableSet_cyl L v), ← hρ'_fst,
        Measure.map_apply measurable_fst ((measurableSet_cyl L v).preimage s.hΦ_meas)]
      rfl
    let A1 : Set (s.Z × Fin m) := Φ' ⁻¹' cyl L v
    let A2 : Set (s.Z × Fin m) := (s.Φ ∘ Prod.fst) ⁻¹' cyl L v
    let D : Set (s.Z × Fin m) := ⋃ i : Fin L, {p : s.Z × Fin m | Φ' p (i : ℤ) ≠ s.Φ p.1 (i : ℤ)}
    have hA1_sub : A1 ⊆ A2 ∪ D := by
      intro p hp
      by_cases hD : p ∈ D
      · exact Or.inr hD
      · left
        simp only [D, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hD
        intro i
        exact (hD i).symm.trans (hp i)
    have hA2_sub : A2 ⊆ A1 ∪ D := by
      intro p hp
      by_cases hD : p ∈ D
      · exact Or.inr hD
      · left
        simp only [D, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hD
        intro i
        exact (hD i).trans (hp i)
    have hD_le : ρ' D ≤ ENNReal.ofReal ((L : ℝ) * ε') := by
      have h_each_i : ∀ i : Fin L, ρ' {p : s.Z × Fin m | Φ' p (i : ℤ) ≠ s.Φ p.1 (i : ℤ)} =
          ρ' {p : s.Z × Fin m | Φ' p 0 ≠ s.Φ p.1 0} := by
        intro i
        have hpre : T'^[(i : ℕ)] ⁻¹' {p : s.Z × Fin m | Φ' p 0 ≠ s.Φ p.1 0} =
            {p : s.Z × Fin m | Φ' p (i : ℤ) ≠ s.Φ p.1 (i : ℤ)} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_setOf_eq]
          have hiter1 : ∀ k : ℕ, Φ' (T'^[k] p) = leftShift^[k] (Φ' p) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply', hΦ'_comm, ih, Function.iterate_succ_apply']
          have hiter2 : ∀ k : ℕ, s.Φ (T'^[k] p).1 = leftShift^[k] (s.Φ p.1) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              change s.Φ (s.T (T'^[k] p).1) = _
              rw [s.hΦ_comm, ih, Function.iterate_succ_apply']
          rw [hiter1, hiter2, leftShift_iterate, leftShift_iterate, zero_add]
        have hmeas0 : MeasurableSet {p : s.Z × Fin m | Φ' p 0 ≠ s.Φ p.1 0} := by
          have : {p : s.Z × Fin m | Φ' p 0 ≠ s.Φ p.1 0} =
              (fun p => (Φ' p 0, s.Φ p.1 0)) ⁻¹' {q : Bool × Bool | q.1 ≠ q.2} := rfl
          rw [this]
          exact MeasurableSet.of_discrete.preimage
            (((measurable_pi_apply 0).comp hΦ'_meas).prodMk ((measurable_pi_apply 0).comp (s.hΦ_meas.comp measurable_fst)))
        rw [← hpre, (hρ'_erg.toMeasurePreserving.iterate (i : ℕ)).measure_preimage hmeas0.nullMeasurableSet]
      calc ρ' D
          ≤ ∑ i : Fin L, ρ' {p | Φ' p (i : ℤ) ≠ s.Φ p.1 (i : ℤ)} := measure_iUnion_fintype_le _ _
        _ = (L : ℝ≥0∞) * ρ' {p | Φ' p 0 ≠ s.Φ p.1 0} := by simp_rw [h_each_i]; simp
        _ ≤ (L : ℝ≥0∞) * ENNReal.ofReal ε' := by gcongr
        _ = ENNReal.ofReal ((L : ℝ) * ε') := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
    have hD_toReal : (ρ' D).toReal ≤ (L : ℝ) * ε' := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD_le
      rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg L) hε'.le)] at this
    have hle1 : (ρ' A1).toReal ≤ (ρ' A2).toReal + (ρ' D).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (le_trans (measure_mono hA1_sub) (measure_union_le _ _))
    have hle2 : (ρ' A2).toReal ≤ (ρ' A1).toReal + (ρ' D).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (le_trans (measure_mono hA2_sub) (measure_union_le _ _))
    rw [h1, h2]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨{
    level := s.level + 1
    Z := s.Z × Fin m
    mZ := inferInstance
    T := T'
    ρ := ρ'
    hρ := hρ'_prob
    hErg := hρ'_erg
    π := s.π ∘ Prod.fst
    hπ_meas := s.hπ_meas.comp measurable_fst
    hπ_comm := fun p => s.hπ_comm p.1
    hπ_map := by rw [← Measure.map_map s.hπ_meas measurable_fst, hρ'_fst, s.hπ_map]
    Φ := Φ'
    hΦ_meas := hΦ'_meas
    hΦ_comm := hΦ'_comm
    Q := Q'
    hQ := hQ'_pos
    r := r'
    hr_meas := hr'_meas
    hr_comm := hr'_comm
    Qs := Qs'
    hQs_pos := fun j => Fin.lastCases (by simpa [Qs'] using hQ'_pos) (fun j0 => by simpa [Qs'] using s.hQs_pos j0) j
    hQs_ge := fun j => Fin.lastCases (by simpa [Qs', Q', n] using hm_pow) (fun j0 => by simpa [Qs'] using s.hQs_ge j0) j
    hQs_div := fun j => Fin.lastCases (by simp [Qs']) (fun j0 => by simpa [Qs'] using dvd_mul_of_dvd_right (s.hQs_div j0) m) j
    μs := μs'
    δs := δs'
    hδs := fun j => Fin.lastCases (by simp [δs', δ, n]) (fun j0 => by simpa [δs'] using s.hδs j0) j
    hgood := hgood'
    distBound := s.distBound + ε'
    hdist_nn := add_nonneg s.hdist_nn hε'.le
    hdist := h_dist_new
  }, rfl, rfl,
    fun j => ⟨by change Qs' j.castSucc = s.Qs j; exact Fin.snoc_castSucc _ _ _,
              by change μs' j.castSucc = s.μs j; exact Fin.snoc_castSucc _ _ _,
              by change δs' j.castSucc = s.δs j; exact Fin.snoc_castSucc _ _ _⟩,
    by change Qs' (Fin.last s.level) = Q'; exact Fin.snoc_last _ _,
    by change μs' (Fin.last s.level) = ν_prev; exact Fin.snoc_last _ _,
    h_cyl_step⟩

/-! ### Section 5: Weak* limit and joining properties -/

noncomputable def clopenInd {α : Type*} [TopologicalSpace α] (U : Set α) (hU : IsClopen U) :
    BoundedContinuousFunction α ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨U.indicator (1 : α → ℝ), hU.continuous_indicator continuous_const⟩ 1 fun x y => by
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy]

lemma integral_clopenInd {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (P : ProbabilityMeasure α) (U : Set α) (hU : IsClopen U) :
    ∫ x, clopenInd U hU x ∂(P : Measure α) = ((P : Measure α) U).toReal := by
  change ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂(P : Measure α) = _
  rw [integral_indicator_const (1 : ℝ) hU.isOpen.measurableSet]
  simp [Measure.real]

lemma mapClusterPt_clopen_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {Pseq : ℕ → ProbabilityMeasure α} {Plim : ProbabilityMeasure α}
    (hclust : MapClusterPt Plim atTop Pseq)
    (U : Set α) (hU : IsClopen U) {c : ℝ}
    (hconst : ∀ n, ((Pseq n : Measure α) U).toReal = c) :
    ((Plim : Measure α) U).toReal = c := by
  have hcont : Continuous (fun P : ProbabilityMeasure α => ∫ x, clopenInd U hU x ∂(P : Measure α)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (clopenInd U hU)
  have hmc : MapClusterPt (∫ x, clopenInd U hU x ∂(Plim : Measure α)) atTop
      (fun n => ∫ x, clopenInd U hU x ∂(Pseq n : Measure α)) :=
    hclust.map hcont.continuousAt tendsto_map
  have hfun : (fun n => ∫ x, clopenInd U hU x ∂(Pseq n : Measure α)) = fun _ => c := by
    ext n; rw [integral_clopenInd, hconst n]
  rw [hfun, integral_clopenInd] at hmc
  by_contra hne
  have hfreq := mapClusterPt_iff_frequently.1 hmc {c}ᶜ (isOpen_compl_singleton.mem_nhds hne)
  obtain ⟨_, h0⟩ := hfreq.exists
  exact h0 rfl

lemma mapClusterPt_clopen_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {Pseq : ℕ → ProbabilityMeasure α} {Plim : ProbabilityMeasure α}
    (hclust : MapClusterPt Plim atTop Pseq)
    (U : Set α) (hU : IsClopen U) {N0 : ℕ} {B : ℝ}
    (hle : ∀ n ≥ N0, ((Pseq n : Measure α) U).toReal ≤ B) :
    ((Plim : Measure α) U).toReal ≤ B := by
  have hcont : Continuous (fun P : ProbabilityMeasure α => ∫ x, clopenInd U hU x ∂(P : Measure α)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (clopenInd U hU)
  have hmc : MapClusterPt (∫ x, clopenInd U hU x ∂(Plim : Measure α)) atTop
      (fun n => ∫ x, clopenInd U hU x ∂(Pseq n : Measure α)) :=
    hclust.map hcont.continuousAt tendsto_map
  rw [integral_clopenInd] at hmc
  by_contra hgt
  push_neg at hgt
  have hfreq := mapClusterPt_iff_frequently.1 hmc (Set.Ioi B) (isOpen_Ioi.mem_nhds hgt)
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hn, hval⟩ := hfreq N0
  rw [integral_clopenInd] at hval
  exact not_lt_of_ge (hle n hn) hval

lemma mapClusterPt_clopen_abs_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {Pseq : ℕ → ProbabilityMeasure α} {Plim : ProbabilityMeasure α}
    (hclust : MapClusterPt Plim atTop Pseq)
    (U : Set α) (hU : IsClopen U) {N0 : ℕ} {c B : ℝ}
    (hle : ∀ n ≥ N0, |((Pseq n : Measure α) U).toReal - c| ≤ B) :
    |((Plim : Measure α) U).toReal - c| ≤ B := by
  have h1 : ((Plim : Measure α) U).toReal ≤ c + B :=
    mapClusterPt_clopen_le hclust U hU (N0 := N0) fun n hn => by
      have := (abs_sub_le_iff.1 (hle n hn)).1; linarith
  have h2 : c - B ≤ ((Plim : Measure α) U).toReal := by
    have hcont : Continuous (fun P : ProbabilityMeasure α => ∫ x, clopenInd U hU x ∂(P : Measure α)) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction (clopenInd U hU)
    have hmc : MapClusterPt (∫ x, clopenInd U hU x ∂(Plim : Measure α)) atTop
        (fun n => ∫ x, clopenInd U hU x ∂(Pseq n : Measure α)) :=
      hclust.map hcont.continuousAt tendsto_map
    rw [integral_clopenInd] at hmc
    by_contra hlt
    push_neg at hlt
    have hfreq := mapClusterPt_iff_frequently.1 hmc (Set.Iio (c - B)) (isOpen_Iio.mem_nhds hlt)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hn, hval⟩ := hfreq N0
    simp only [Set.mem_Iio, integral_clopenInd] at hval
    have := (abs_sub_le_iff.1 (hle n hn)).2
    linarith
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

lemma mapClusterPt_clopen_pos {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {Pseq : ℕ → ProbabilityMeasure α} {Plim : ProbabilityMeasure α}
    (hclust : MapClusterPt Plim atTop Pseq)
    (U : Set α) (hU : IsClopen U) (hpos : 0 < (Plim : Measure α) U) (N0 : ℕ) :
    ∃ n ≥ N0, 0 < (Pseq n : Measure α) U := by
  have hpos_r : 0 < ((Plim : Measure α) U).toReal :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hcont : Continuous (fun P : ProbabilityMeasure α => ∫ x, clopenInd U hU x ∂(P : Measure α)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (clopenInd U hU)
  have hmc : MapClusterPt (∫ x, clopenInd U hU x ∂(Plim : Measure α)) atTop
      (fun n => ∫ x, clopenInd U hU x ∂(Pseq n : Measure α)) :=
    hclust.map hcont.continuousAt tendsto_map
  rw [integral_clopenInd] at hmc
  have hfreq := mapClusterPt_iff_frequently.1 hmc (Set.Ioi 0) (isOpen_Ioi.mem_nhds hpos_r)
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hn, hval⟩ := hfreq N0
  rw [integral_clopenInd] at hval
  exact ⟨n, hn, ENNReal.toReal_pos_iff.1 hval |>.1⟩

/-! ### Section 6: Uniform Birkhoff average bound and main theorem -/

lemma birkhoff_avg_bound_from_good_blocks
    (Q L M : ℕ) (hQ : 0 < Q) (hM : 2 ≤ M)
    (y : ShiftSpace) (v : Fin L → Bool) (c δ : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s0 : ℕ) (hs0 : s0 < Q)
    (hblocks : ∀ t : Fin (M - 1),
      |wordFreq Q L (fun i : Fin Q => y ((s0 + (t : ℕ) * Q + (i : ℕ) : ℕ) : ℤ)) v - c| ≤ δ) :
    |((M * Q : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (M * Q),
        (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] y)) - c| ≤
      δ + (L : ℝ) / (Q : ℝ) + 1 / (M : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hM_pos : (0 : ℝ) < M := by positivity
  have hN_pos : (0 : ℝ) < (M * Q : ℕ) := by positivity
  let f : ℕ → ℝ := fun k => (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] y)
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    by_cases h : leftShift^[k] y ∈ cyl L v <;> simp [f, h]
  have hf_le : ∀ k, f k ≤ 1 := fun k => by
    by_cases h : leftShift^[k] y ∈ cyl L v <;> simp [f, h]
  let blockSet : Fin (M - 1) → Finset ℕ := fun t =>
    (Finset.range Q).image (fun i => s0 + (t : ℕ) * Q + i)
  let U : Finset ℕ := Finset.univ.biUnion blockSet
  have hU_sub : U ⊆ Finset.range (M * Q) := by
    intro k hk
    simp only [U, blockSet, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_range,
      true_and] at hk ⊢
    obtain ⟨t, i, hi, rfl⟩ := hk
    have ht : (t : ℕ) + 1 ≤ M - 1 := t.2
    have hMQ : (M - 1) * Q + Q = M * Q := by
      cases M with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    nlinarith
  have hblock_disj : (Set.univ : Set (Fin (M - 1))).PairwiseDisjoint blockSet := by
    intro t1 _ t2 _ hne
    refine Finset.disjoint_left.2 fun k hk1 hk2 => ?_
    simp only [blockSet, Finset.mem_image, Finset.mem_range] at hk1 hk2
    obtain ⟨i1, hi1, rfl⟩ := hk1
    obtain ⟨i2, hi2, heq⟩ := hk2
    have hteq : (t1 : ℕ) = (t2 : ℕ) := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have : (t1 : ℕ) + 1 ≤ (t2 : ℕ) := hlt
        nlinarith
      · have : (t2 : ℕ) + 1 ≤ (t1 : ℕ) := hgt
        nlinarith
    exact hne (Fin.ext hteq)
  have hblock_card : ∀ t : Fin (M - 1), (blockSet t).card = Q := fun t => by
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hU_card : U.card = (M - 1) * Q := by
    rw [Finset.card_biUnion (fun a _ b _ hab => hblock_disj (Set.mem_univ a) (Set.mem_univ b) hab)]
    simp_rw [hblock_card]
    simp
  have hrem_card : (Finset.range (M * Q) \ U).card = Q := by
    have h1 := Finset.card_sdiff_add_card_eq_card hU_sub
    rw [hU_card, Finset.card_range] at h1
    have h2 : M * Q = (M - 1) * Q + Q := by
      cases M with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  have hsum_split : ∑ k ∈ Finset.range (M * Q), f k =
      (∑ t : Fin (M - 1), ∑ k ∈ blockSet t, f k) + ∑ k ∈ Finset.range (M * Q) \ U, f k := by
    rw [← Finset.sum_sdiff hU_sub, add_comm,
      Finset.sum_biUnion (fun a _ b _ hab => hblock_disj (Set.mem_univ a) (Set.mem_univ b) hab)]
  have hblock_err : ∀ t : Fin (M - 1),
      |(∑ k ∈ blockSet t, f k) - (Q : ℝ) * c| ≤ (Q : ℝ) * δ + (L : ℝ) := by
    intro t
    have hsum_t : ∑ k ∈ blockSet t, f k =
        ∑ i ∈ Finset.range Q, (cyl L v).indicator (1 : ShiftSpace → ℝ)
          (leftShift^[i] (leftShift^[s0 + (t : ℕ) * Q] y)) := by
      rw [Finset.sum_image (fun a _ b _ hab => by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f]
      rw [← Function.iterate_add_apply, add_comm]
    have h_bd := abs_wordFreq_sub_birkhoff_le Q L hQ (leftShift^[s0 + (t : ℕ) * Q] y) v
    have h_word_eq : (fun i : Fin Q => leftShift^[s0 + (t : ℕ) * Q] y (i : ℤ)) =
        fun i : Fin Q => y ((s0 + (t : ℕ) * Q + (i : ℕ) : ℕ) : ℤ) := by
      ext i; rw [leftShift_iterate, add_comm, ← Nat.cast_add]
    rw [h_word_eq] at h_bd
    have h_tri : |(Q : ℝ)⁻¹ * (∑ k ∈ blockSet t, f k) - c| ≤ δ + (L : ℝ) / (Q : ℝ) := by
      rw [hsum_t]
      calc |(Q : ℝ)⁻¹ * (∑ i ∈ Finset.range Q, (cyl L v).indicator (1 : ShiftSpace → ℝ)
              (leftShift^[i] (leftShift^[s0 + (t : ℕ) * Q] y))) - c|
          ≤ |(Q : ℝ)⁻¹ * (∑ i ∈ Finset.range Q, (cyl L v).indicator (1 : ShiftSpace → ℝ)
              (leftShift^[i] (leftShift^[s0 + (t : ℕ) * Q] y))) -
              wordFreq Q L (fun i : Fin Q => y ((s0 + (t : ℕ) * Q + (i : ℕ) : ℕ) : ℤ)) v| +
            |wordFreq Q L (fun i : Fin Q => y ((s0 + (t : ℕ) * Q + (i : ℕ) : ℕ) : ℤ)) v - c| :=
              abs_sub_le _ _ _
        _ ≤ (L : ℝ) / (Q : ℝ) + δ := by rw [abs_sub_comm]; exact add_le_add h_bd (hblocks t)
        _ = δ + (L : ℝ) / (Q : ℝ) := add_comm _ _
    have hmul := mul_le_mul_of_nonneg_left h_tri hQ_pos.le
    nth_rw 1 [← abs_of_pos hQ_pos] at hmul
    rw [← abs_mul, mul_sub, mul_inv_cancel_left₀ hQ_pos.ne', mul_add, mul_div_cancel₀ _ hQ_pos.ne'] at hmul
    exact hmul
  have hrem_err : |(∑ k ∈ Finset.range (M * Q) \ U, f k) - (Q : ℝ) * c| ≤ (Q : ℝ) := by
    have h1 : 0 ≤ ∑ k ∈ Finset.range (M * Q) \ U, f k := Finset.sum_nonneg fun k _ => hf_nn k
    have h2 : ∑ k ∈ Finset.range (M * Q) \ U, f k ≤ (Q : ℝ) := by
      calc ∑ k ∈ Finset.range (M * Q) \ U, f k
          ≤ ∑ _k ∈ Finset.range (M * Q) \ U, (1 : ℝ) := Finset.sum_le_sum fun k _ => hf_le k
        _ = (Q : ℝ) := by simp [hrem_card]
    have h3 : 0 ≤ (Q : ℝ) * c := mul_nonneg hQ_pos.le hc0
    have h4 : (Q : ℝ) * c ≤ (Q : ℝ) := by nlinarith
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have htotal : |(∑ k ∈ Finset.range (M * Q), f k) - ((M * Q : ℕ) : ℝ) * c| ≤
      ((M - 1 : ℕ) : ℝ) * ((Q : ℝ) * δ + (L : ℝ)) + (Q : ℝ) := by
    have hMQ : ((M * Q : ℕ) : ℝ) * c = (∑ _t : Fin (M - 1), (Q : ℝ) * c) + (Q : ℝ) * c := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M)
      rw [hM1]; ring
    rw [hsum_split, hMQ]
    have heq : ((∑ t : Fin (M - 1), ∑ k ∈ blockSet t, f k) + ∑ k ∈ Finset.range (M * Q) \ U, f k) -
        ((∑ _t : Fin (M - 1), (Q : ℝ) * c) + (Q : ℝ) * c) =
        (∑ t : Fin (M - 1), ((∑ k ∈ blockSet t, f k) - (Q : ℝ) * c)) +
        ((∑ k ∈ Finset.range (M * Q) \ U, f k) - (Q : ℝ) * c) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [heq]
    calc |(∑ t : Fin (M - 1), ((∑ k ∈ blockSet t, f k) - (Q : ℝ) * c)) +
            ((∑ k ∈ Finset.range (M * Q) \ U, f k) - (Q : ℝ) * c)|
        ≤ |∑ t : Fin (M - 1), ((∑ k ∈ blockSet t, f k) - (Q : ℝ) * c)| +
          |(∑ k ∈ Finset.range (M * Q) \ U, f k) - (Q : ℝ) * c| := abs_add_le _ _
      _ ≤ (∑ t : Fin (M - 1), |(∑ k ∈ blockSet t, f k) - (Q : ℝ) * c|) + (Q : ℝ) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) hrem_err
      _ ≤ (∑ _t : Fin (M - 1), ((Q : ℝ) * δ + (L : ℝ))) + (Q : ℝ) :=
          add_le_add (Finset.sum_le_sum fun t _ => hblock_err t) le_rfl
      _ = ((M - 1 : ℕ) : ℝ) * ((Q : ℝ) * δ + (L : ℝ)) + (Q : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiv : |((M * Q : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (M * Q), f k) - c| ≤
      (((M - 1 : ℕ) : ℝ) * ((Q : ℝ) * δ + (L : ℝ)) + (Q : ℝ)) / ((M * Q : ℕ) : ℝ) := by
    have hmul_eq : (((M * Q : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (M * Q), f k) - c) * ((M * Q : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (M * Q), f k) - ((M * Q : ℕ) : ℝ) * c := by
      field_simp [hN_pos.ne']
    rw [le_div_iff₀ hN_pos]
    nth_rw 2 [← abs_of_pos hN_pos]
    rw [← abs_mul, hmul_eq]
    exact htotal
  refine le_trans hdiv ?_
  rw [Nat.cast_mul, div_le_iff₀ (mul_pos hM_pos hQ_pos)]
  have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M)
  rw [hM1]
  have hδ_nn : 0 ≤ δ := by
    have := hblocks ⟨0, by omega⟩
    exact le_trans (abs_nonneg _) this
  have h1 : (M : ℝ) * (Q : ℝ) * (δ + (L : ℝ) / (Q : ℝ) + 1 / (M : ℝ)) =
      (M : ℝ) * ((Q : ℝ) * δ + (L : ℝ)) + (Q : ℝ) := by
    field_simp [hQ_pos.ne', hM_pos.ne']
  rw [mul_comm (δ + _ + _), h1]
  nlinarith

theorem main_proof :
    ∀ (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ],
      Ergodic leftShift μ →
      ∀ ε : ℝ, 0 < ε →
        ∃ ν : Measure (ℤ → Bool), IsStrictlyErgodic ν ∧ dBar μ ν < ε := by
  intro μ hμ_prob hμ_erg ε hε
  let ε0 : ℝ := min ε 1 / 2
  have hε0_pos : 0 < ε0 := by positivity
  have hε0_lt_ε : ε0 < ε := by
    dsimp [ε0]
    have : min ε 1 ≤ ε := min_le_left _ _
    linarith
  have hε0_le_half : ε0 ≤ 1 / 2 := by
    dsimp [ε0]
    have : min ε 1 ≤ 1 := min_le_right _ _
    linarith
  let epsSeq : ℕ → ℝ := fun k => ε0 / (2 : ℝ) ^ (k + 1)
  have heps_pos : ∀ k, 0 < epsSeq k := fun k => by positivity
  have heps_lt1 : ∀ k, epsSeq k < 1 := fun k => by
    dsimp [epsSeq]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have : ε0 / (2 : ℝ) ^ (k + 1) ≤ ε0 / 1 := div_le_div_of_nonneg_left hε0_pos.le (by norm_num) h2
    linarith
  -- Construct the sequence of stages by recursion using Classical.choose
  let nextStage : ∀ (k : ℕ) (s : Stage μ),
      {s' : Stage μ // ∃ hlev : s'.level = s.level + 1,
        s'.distBound = s.distBound + epsSeq k ∧
        (∀ j : Fin s.level, s'.Qs ⟨j.1, by omega⟩ = s.Qs j ∧
          s'.μs ⟨j.1, by omega⟩ = s.μs j ∧
          s'.δs ⟨j.1, by omega⟩ = s.δs j) ∧
        s'.Qs ⟨s.level, by omega⟩ = s'.Q ∧
        s'.μs ⟨s.level, by omega⟩ = s.ρ.map s.Φ ∧
        ∀ (L : ℕ) (v : Fin L → Bool),
          |((s'.ρ.map s'.Φ) (cyl L v)).toReal - ((s.ρ.map s.Φ) (cyl L v)).toReal| ≤ (L : ℝ) * epsSeq k} :=
    fun k s => ⟨Classical.choose (stepStage s (heps_pos k) (heps_lt1 k)),
      Classical.choose_spec (stepStage s (heps_pos k) (heps_lt1 k))⟩
  let stageSeq : ℕ → Stage μ := Nat.rec (stageZero μ hμ_erg) (fun k s => (nextStage k s).1)
  have hlevel : ∀ k, (stageSeq k).level = k := by
    intro k
    induction k with
    | zero => change (stageZero μ hμ_erg).level = 0; rfl
    | succ k ih =>
      change (nextStage k (stageSeq k)).1.level = k + 1
      rw [(nextStage k (stageSeq k)).2.choose, ih]
  have hdist_eq : ∀ k, (stageSeq k).distBound = ∑ i ∈ Finset.range k, epsSeq i := by
    intro k
    induction k with
    | zero => change (stageZero μ hμ_erg).distBound = _; simp [stageZero]
    | succ k ih =>
      change (nextStage k (stageSeq k)).1.distBound = _
      rw [(nextStage k (stageSeq k)).2.choose_spec.1, ih, Finset.sum_range_succ]
  have hdist_lt : ∀ k, (stageSeq k).distBound ≤ ε0 := by
    intro k
    rw [hdist_eq]
    have hgeom : ∑ i ∈ Finset.range k, epsSeq i = ε0 * (1 - (1 / 2 : ℝ) ^ k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [epsSeq]
        rw [one_div_pow, one_div_pow, pow_succ]
        field_simp
        ring
    rw [hgeom]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    nlinarith
  let pushΦ : ℕ → Measure ShiftSpace := fun k =>
    @Measure.map _ _ (stageSeq k).mZ _ (stageSeq k).Φ (stageSeq k).ρ
  have h_step_cyl : ∀ (k L : ℕ) (v : Fin L → Bool),
      |(pushΦ (k + 1) (cyl L v)).toReal -
        (pushΦ k (cyl L v)).toReal| ≤ (L : ℝ) * epsSeq k :=
    fun k L v => (nextStage k (stageSeq k)).2.choose_spec.2.2.2.2 L v
  have h_multi_cyl : ∀ (n m L : ℕ) (hnm : n ≤ m) (v : Fin L → Bool),
      |(pushΦ m (cyl L v)).toReal -
        (pushΦ n (cyl L v)).toReal| ≤ (L : ℝ) * (ε0 / (2 : ℝ) ^ n) := by
    intro n m L hnm v
    have htele : ∀ d : ℕ,
        |(pushΦ (n + d) (cyl L v)).toReal -
          (pushΦ n (cyl L v)).toReal| ≤
          (L : ℝ) * ∑ i ∈ Finset.range d, epsSeq (n + i) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep := h_step_cyl (n + d) L v
        have htri := abs_sub_le
          (pushΦ (n + d + 1) (cyl L v)).toReal
          (pushΦ (n + d) (cyl L v)).toReal
          (pushΦ n (cyl L v)).toReal
        exact le_trans htri (by linarith)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine le_trans (htele d) ?_
    gcongr
    have hsum : ∑ i ∈ Finset.range d, epsSeq (n + i) = (ε0 / (2 : ℝ) ^ n) * (1 - (1 / 2 : ℝ) ^ d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_add_right n d)]
        dsimp [epsSeq]
        simp only [one_div_pow, pow_add, pow_succ]
        field_simp
        ring
    rw [hsum]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
    have : 0 ≤ ε0 / (2 : ℝ) ^ n := by positivity
    nlinarith
  have h_spec_persist : ∀ (n m : ℕ) (hnm : n < m),
      let jn : Fin (stageSeq m).level := ⟨n, by rw [hlevel]; exact hnm⟩
      (stageSeq m).Qs jn = (stageSeq (n + 1)).Q ∧
      (stageSeq m).μs jn = pushΦ n ∧
      (stageSeq m).δs jn = (1 : ℝ) / (2 : ℝ) ^ (n + 1) := by
    intro n m hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hnm)
    induction d with
    | zero =>
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · have h1 := (nextStage n (stageSeq n)).2.choose_spec.2.2.1
        convert h1 using 2
        ext; exact (hlevel n).symm
      · have h1 := (nextStage n (stageSeq n)).2.choose_spec.2.2.2.1
        convert h1 using 2
        ext; exact (hlevel n).symm
      · exact (stageSeq (n + 1)).hδs ⟨n, by have := hlevel (n + 1); omega⟩
    | succ d ih =>
      have hpers := (nextStage (n + 1 + d) (stageSeq (n + 1 + d))).2.choose_spec.2.1 ⟨n, by rw [hlevel]; omega⟩
      have hih := ih (by omega)
      dsimp only at hih ⊢
      refine ⟨?_, ?_, ?_⟩
      · exact (hpers.1).trans hih.1
      · exact (hpers.2.1).trans hih.2.1
      · exact (hpers.2.2).trans hih.2.2
  -- Define lamSeq as ProbabilityMeasure (ShiftSpace × ShiftSpace)
  let lamMeas : ℕ → Measure (ShiftSpace × ShiftSpace) := fun k =>
    @Measure.map _ _ (stageSeq k).mZ _ (fun z => ((stageSeq k).π z, (stageSeq k).Φ z)) (stageSeq k).ρ
  have hlam_prob : ∀ k, IsProbabilityMeasure (lamMeas k) := fun k => by
    letI : MeasurableSpace (stageSeq k).Z := (stageSeq k).mZ
    haveI : IsProbabilityMeasure (stageSeq k).ρ := (stageSeq k).hρ
    exact Measure.isProbabilityMeasure_map ((stageSeq k).hπ_meas.prodMk (stageSeq k).hΦ_meas).aemeasurable
  let Pseq : ℕ → ProbabilityMeasure (ShiftSpace × ShiftSpace) := fun k =>
    ⟨lamMeas k, hlam_prob k⟩
  obtain ⟨Plim, hclust⟩ := exists_clusterPt_of_compactSpace (atTop.map Pseq)
  have hmap_clust : MapClusterPt Plim atTop Pseq := hclust
  let lam : Measure (ShiftSpace × ShiftSpace) := Plim
  let ν : Measure ShiftSpace := lam.map Prod.snd
  haveI : IsProbabilityMeasure lam := Plim.prop
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hlam_fst : lam.map Prod.fst = μ := by
    refine ext_of_generate_finite finCylFamily generateFrom_finCylFamily isPiSystem_finCylFamily ?_
      (by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp)
    rintro A (rfl | ⟨s, f, rfl⟩)
    · simp
    · rw [Measure.map_apply measurable_fst (measurableSet_finCyl s f)]
      have hcl : IsClopen (finCyl s f ×ˢ (Set.univ : Set ShiftSpace)) :=
        (isClopen_finCyl s f).prod isClopen_univ
      have hconst : ∀ k, ((Pseq k : Measure (ShiftSpace × ShiftSpace)) (finCyl s f ×ˢ Set.univ)).toReal =
          (μ (finCyl s f)).toReal := by
        intro k
        letI : MeasurableSpace (stageSeq k).Z := (stageSeq k).mZ
        have h1 : lamMeas k (finCyl s f ×ˢ Set.univ) = μ (finCyl s f) := by
          dsimp [lamMeas]
          rw [Measure.map_apply ((stageSeq k).hπ_meas.prodMk (stageSeq k).hΦ_meas) hcl.isOpen.measurableSet]
          have hpre : (fun z => ((stageSeq k).π z, (stageSeq k).Φ z)) ⁻¹' (finCyl s f ×ˢ Set.univ) =
              (stageSeq k).π ⁻¹' finCyl s f := by ext z; simp
          rw [hpre, ← Measure.map_apply (stageSeq k).hπ_meas (measurableSet_finCyl s f), (stageSeq k).hπ_map]
        exact congr_arg ENNReal.toReal h1
      have heq := mapClusterPt_clopen_eq hmap_clust (finCyl s f ×ˢ Set.univ) hcl hconst
      have hpre : Prod.fst ⁻¹' finCyl s f = finCyl s f ×ˢ (Set.univ : Set ShiftSpace) := by ext ⟨x, y⟩; simp
      rw [hpre]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 heq
  have hlam_mp : MeasurePreserving (Prod.map leftShift leftShift) lam lam := by
    refine ⟨measurable_leftShift.prodMap measurable_leftShift, ?_⟩
    refine ext_of_generate_finite prodCylFamily generateFrom_prodCylFamily isPiSystem_prodCylFamily ?_
      (by rw [Measure.map_apply (measurable_leftShift.prodMap measurable_leftShift) MeasurableSet.univ]; simp)
    rintro A (rfl | ⟨s1, f1, s2, f2, rfl⟩)
    · simp
    · have hcl : IsClopen (finCyl s1 f1 ×ˢ finCyl s2 f2) :=
        (isClopen_finCyl s1 f1).prod (isClopen_finCyl s2 f2)
      have hcl_pre : IsClopen (Prod.map leftShift leftShift ⁻¹' (finCyl s1 f1 ×ˢ finCyl s2 f2)) :=
        hcl.preimage (continuous_leftShift.prodMap continuous_leftShift)
      rw [Measure.map_apply (measurable_leftShift.prodMap measurable_leftShift) hcl.isOpen.measurableSet]
      have h_eq_k : ∀ k, (lamMeas k (Prod.map leftShift leftShift ⁻¹' (finCyl s1 f1 ×ˢ finCyl s2 f2))).toReal =
          (lamMeas k (finCyl s1 f1 ×ˢ finCyl s2 f2)).toReal := by
        intro k
        have hmp_k : MeasurePreserving (Prod.map leftShift leftShift) (lamMeas k) (lamMeas k) :=
          (stageSeq k).lam_mp
        rw [hmp_k.measure_preimage hcl.isOpen.measurableSet.nullMeasurableSet]
      -- Compare the two continuous functionals on ProbabilityMeasure via cluster point
      let g : BoundedContinuousFunction (ShiftSpace × ShiftSpace) ℝ :=
        clopenInd _ hcl_pre - clopenInd _ hcl
      have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
      have hmc : MapClusterPt (∫ p, g p ∂(Plim : Measure (ShiftSpace × ShiftSpace))) atTop
          (fun k => ∫ p, g p ∂(Pseq k : Measure (ShiftSpace × ShiftSpace))) :=
        hmap_clust.map hcont.continuousAt tendsto_map
      have hzero : ∀ k, ∫ p, g p ∂(Pseq k : Measure (ShiftSpace × ShiftSpace)) = 0 := by
        intro k
        dsimp [g]
        rw [integral_sub
          ((clopenInd _ hcl_pre).integrable _) ((clopenInd _ hcl).integrable _),
          integral_clopenInd, integral_clopenInd]
        change (lamMeas k _).toReal - (lamMeas k _).toReal = 0
        rw [h_eq_k k, sub_self]
      have hlim0 : ∫ p, g p ∂(Plim : Measure (ShiftSpace × ShiftSpace)) = 0 := by
        have hfun : (fun k => ∫ p, g p ∂(Pseq k : Measure (ShiftSpace × ShiftSpace))) = fun _ => 0 :=
          funext hzero
        rw [hfun] at hmc
        by_contra hne
        have hfreq := mapClusterPt_iff_frequently.1 hmc {0}ᶜ (isOpen_compl_singleton.mem_nhds hne)
        obtain ⟨_, h0⟩ := hfreq.exists
        exact h0 rfl
      dsimp [g] at hlim0
      rw [integral_sub
        ((clopenInd _ hcl_pre).integrable _) ((clopenInd _ hcl).integrable _),
        integral_clopenInd, integral_clopenInd, sub_eq_zero] at hlim0
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hlim0
  have hν_mp : MeasurePreserving leftShift ν ν := by
    refine ⟨measurable_leftShift, ?_⟩
    dsimp [ν]
    rw [Measure.map_map measurable_leftShift measurable_snd]
    have hcomp : leftShift ∘ Prod.snd = Prod.snd ∘ Prod.map leftShift leftShift := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_leftShift.prodMap measurable_leftShift), hlam_mp.map_eq]
  have h_joining : IsJoining μ ν lam := ⟨inferInstance, hlam_mp, hlam_fst, rfl⟩
  have h_dbar_lt : dBar μ ν < ε := by
    let D0 : Set (ShiftSpace × ShiftSpace) := {p | p.1 0 ≠ p.2 0}
    have hD0_cl : IsClopen D0 := by
      have : D0 = (fun p : ShiftSpace × ShiftSpace => (p.1 0, p.2 0)) ⁻¹' {q : Bool × Bool | q.1 ≠ q.2} := rfl
      rw [this]
      exact (isClopen_discrete _).preimage
        (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 0).comp continuous_snd))
    have hD0_le : (lam D0).toReal ≤ ε0 := by
      refine mapClusterPt_clopen_le hmap_clust D0 hD0_cl (N0 := 0) fun k _ => ?_
      letI : MeasurableSpace (stageSeq k).Z := (stageSeq k).mZ
      have h1 : lamMeas k D0 = (stageSeq k).ρ {z | (stageSeq k).Φ z 0 ≠ (stageSeq k).π z 0} := by
        dsimp [lamMeas]
        rw [Measure.map_apply ((stageSeq k).hπ_meas.prodMk (stageSeq k).hΦ_meas) hD0_cl.isOpen.measurableSet]
        congr 1; ext z; simp [D0, ne_comm]
      change (lamMeas k D0).toReal ≤ ε0
      rw [h1]
      have hle1 : (stageSeq k).ρ {z | (stageSeq k).Φ z 0 ≠ (stageSeq k).π z 0} ≤ ENNReal.ofReal ε0 :=
        le_trans (stageSeq k).hdist (ENNReal.ofReal_le_ofReal (hdist_lt k))
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
      rwa [ENNReal.toReal_ofReal hε0_pos.le] at this
    have h_bdd : BddBelow {r : ℝ | ∃ lam', IsJoining μ ν lam' ∧ r = (lam' {p | p.1 0 ≠ p.2 0}).toReal} :=
      ⟨0, by rintro r ⟨lam', _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have h_le : dBar μ ν ≤ (lam D0).toReal := csInf_le h_bdd ⟨lam, h_joining, rfl⟩
    exact lt_of_le_of_lt (le_trans h_le hD0_le) hε0_lt_ε
  -- Now prove IsStrictlyErgodic ν
  have hν_strict : IsStrictlyErgodic ν := by
    refine ⟨inferInstance, hν_mp, fun η hη_prob hη_mp hη_supp => ?_⟩
    refine eq_of_cyl_eq hη_mp hν_mp fun L v => ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    refine eq_of_forall_dist_le fun τ hτ => ?_
    rw [Real.dist_eq]
    -- Choose n ≥ L large enough
    obtain ⟨n, hnL, hn1, hn2, hn3⟩ : ∃ n : ℕ, L ≤ n + 1 ∧
        (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ τ / 4 ∧
        (L : ℝ) / ((2 : ℝ) ^ (n + 1) : ℝ) ≤ τ / 4 ∧
        (L : ℝ) * (ε0 / (2 : ℝ) ^ n) ≤ τ / 4 := by
      have h_tend : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h_t1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        h_tend.comp (tendsto_add_atTop_nat 1)
      have h_t2 : Tendsto (fun n : ℕ => (L : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
        simpa using h_t1.const_mul (L : ℝ)
      have h_t3 : Tendsto (fun n : ℕ => ((L : ℝ) * ε0) * ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa using h_tend.const_mul ((L : ℝ) * ε0)
      have h1 := (Metric.tendsto_atTop.1 h_t1 (τ / 4) (by positivity))
      have h2 := (Metric.tendsto_atTop.1 h_t2 (τ / 4) (by positivity))
      have h3 := (Metric.tendsto_atTop.1 h_t3 (τ / 4) (by positivity))
      obtain ⟨N1, hN1⟩ := h1
      obtain ⟨N2, hN2⟩ := h2
      obtain ⟨N3, hN3⟩ := h3
      let n := max (max L N1) (max N2 N3)
      refine ⟨n, by omega, ?_, ?_, ?_⟩
      · have := hN1 n (le_trans (le_max_right _ _) (le_max_left _ _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this.le
      · have := hN2 n (le_trans (le_max_left _ _) (le_max_right _ _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        rw [div_eq_mul_inv]
        simpa [one_div] using this.le
      · have := hN3 n (le_trans (le_max_right _ _) (le_max_right _ _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        rw [div_eq_mul_inv, ← mul_assoc]
        simpa [one_div] using this.le
    obtain ⟨M, hM2, hM_inv⟩ : ∃ M : ℕ, 2 ≤ M ∧ (1 : ℝ) / (M : ℝ) ≤ τ / 4 := by
      obtain ⟨M, hM⟩ := exists_nat_gt (4 / τ)
      refine ⟨max M 2, le_max_right _ _, ?_⟩
      have hM_pos : (0 : ℝ) < (max M 2 : ℕ) := by positivity
      rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 : 4 < (M : ℝ) * τ := (div_lt_iff₀ hτ).1 hM
      have h2 : (M : ℝ) ≤ (max M 2 : ℕ) := by exact_mod_cast le_max_left M 2
      nlinarith
    let Qn : ℕ := (stageSeq (n + 1)).Q
    have hQn_pos : 0 < Qn := (stageSeq (n + 1)).hQ
    have hQn_ge : 2 ^ (n + 1) ≤ Qn := by
      have h1 := (stageSeq (n + 1)).hQs_ge ⟨n, by have := hlevel (n + 1); omega⟩
      have h2 := (h_spec_persist n (n + 1) (Nat.lt_succ_self n)).1
      simpa [Qn] using h2 ▸ h1
    let N : ℕ := M * Qn
    let c : ℝ := (pushΦ n (cyl L v)).toReal
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hc1 : c ≤ 1 := by
      letI : MeasurableSpace (stageSeq n).Z := (stageSeq n).mZ
      haveI : IsProbabilityMeasure (stageSeq n).ρ := (stageSeq n).hρ
      haveI : IsProbabilityMeasure (pushΦ n) :=
        Measure.isProbabilityMeasure_map (stageSeq n).hΦ_meas.aemeasurable
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := pushΦ n) (s := cyl L v))
    have hc_dist : |(ν (cyl L v)).toReal - c| ≤ (L : ℝ) * (ε0 / (2 : ℝ) ^ n) := by
      have hcl : IsClopen ((Set.univ : Set ShiftSpace) ×ˢ cyl L v) :=
        isClopen_univ.prod (isClopen_cyl L v)
      have hν_eq : ν (cyl L v) = lam (Set.univ ×ˢ cyl L v) := by
        dsimp [ν]
        rw [Measure.map_apply measurable_snd (measurableSet_cyl L v)]
        congr 1; ext ⟨x, y⟩; simp
      rw [hν_eq]
      refine mapClusterPt_clopen_abs_le hmap_clust (Set.univ ×ˢ cyl L v) hcl (N0 := n) fun m hm => ?_
      letI : MeasurableSpace (stageSeq m).Z := (stageSeq m).mZ
      have h1 : lamMeas m (Set.univ ×ˢ cyl L v) = pushΦ m (cyl L v) := by
        dsimp [lamMeas, pushΦ]
        rw [Measure.map_apply ((stageSeq m).hπ_meas.prodMk (stageSeq m).hΦ_meas) hcl.isOpen.measurableSet,
          Measure.map_apply (stageSeq m).hΦ_meas (measurableSet_cyl L v)]
        congr 1; ext z; simp
      change |((lamMeas m (Set.univ ×ˢ cyl L v)).toReal) - c| ≤ _
      rw [h1]
      exact h_multi_cyl n m L hm v
    -- Uniform bound on measureSupport ν
    have h_unif : ∀ y ∈ measureSupport ν,
        |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] y)) -
          (ν (cyl L v)).toReal| ≤ τ := by
      intro y hy
      let U : Set ShiftSpace := cyl (N + L) (fun i : Fin (N + L) => y (i : ℤ))
      have hU_cl : IsClopen U := isClopen_cyl _ _
      have hyU : y ∈ U := fun i => rfl
      have hνU_pos : 0 < ν U := hy U hU_cl.isOpen hyU
      have hlamU_pos : 0 < lam (Set.univ ×ˢ U) := by
        have : ν U = lam (Set.univ ×ˢ U) := by
          dsimp [ν]
          rw [Measure.map_apply measurable_snd hU_cl.isOpen.measurableSet]
          congr 1; ext ⟨x, y'⟩; simp
        rwa [← this]
      obtain ⟨m, hm, hlam_m_pos⟩ :=
        mapClusterPt_clopen_pos hmap_clust (Set.univ ×ˢ U) (isClopen_univ.prod hU_cl) hlamU_pos (n + 1)
      letI : MeasurableSpace (stageSeq m).Z := (stageSeq m).mZ
      have h_ne : (stageSeq m).ρ ((stageSeq m).Φ ⁻¹' U) ≠ 0 := by
        have h1 : lamMeas m (Set.univ ×ˢ U) = (stageSeq m).ρ ((stageSeq m).Φ ⁻¹' U) := by
          dsimp [lamMeas]
          rw [Measure.map_apply ((stageSeq m).hπ_meas.prodMk (stageSeq m).hΦ_meas)
            (isClopen_univ.prod hU_cl).isOpen.measurableSet]
          congr 1; ext z; simp
        rw [← h1]
        exact hlam_m_pos.ne'
      have h_nonempty : ((stageSeq m).Φ ⁻¹' U).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, measure_empty] at h_ne
        exact h_ne rfl
      obtain ⟨z, hzU⟩ := h_nonempty
      have h_agree : ∀ k : ℕ, k < N + L → (stageSeq m).Φ z (k : ℤ) = y (k : ℤ) := fun k hk =>
        hzU ⟨k, hk⟩
      have h_sum_eq : ∑ k ∈ Finset.range N, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] y) =
          ∑ k ∈ Finset.range N, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] ((stageSeq m).Φ z)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k < N := Finset.mem_range.1 hk
        have hiff : leftShift^[k] y ∈ cyl L v ↔ leftShift^[k] ((stageSeq m).Φ z) ∈ cyl L v := by
          simp only [cyl, Set.mem_setOf_eq, leftShift_iterate]
          refine forall_congr' fun i => ?_
          have h1 : (i : ℤ) + (k : ℤ) = ((k + (i : ℕ) : ℕ) : ℤ) := by push_cast; ring
          rw [h1, h_agree (k + (i : ℕ)) (by omega)]
        by_cases h : leftShift^[k] y ∈ cyl L v
        · simp [h, hiff.1 h]
        · simp [h, mt hiff.2 h]
      rw [h_sum_eq]
      let jn : Fin (stageSeq m).level := ⟨n, by rw [hlevel]; omega⟩
      have hspec := h_spec_persist n m (by omega)
      have hQs_eq : (stageSeq m).Qs jn = Qn := hspec.1
      have hμs_eq : (stageSeq m).μs jn = pushΦ n := hspec.2.1
      have hδs_eq : (stageSeq m).δs jn = (1 : ℝ) / (2 : ℝ) ^ (n + 1) := hspec.2.2
      let r0 : ℕ := ((stageSeq m).r z : ℕ) % Qn
      let s0 : ℕ := (Qn - r0) % Qn
      have hs0 : s0 < Qn := Nat.mod_lt _ hQn_pos
      have hblocks : ∀ t : Fin (M - 1),
          |wordFreq Qn L (fun i : Fin Qn => (stageSeq m).Φ z ((s0 + (t : ℕ) * Qn + (i : ℕ) : ℕ) : ℤ)) v - c| ≤
            (1 : ℝ) / (2 : ℝ) ^ (n + 1) := by
        intro t
        let b : ℤ := if r0 = 0 then (t : ℤ) else (t : ℤ) + 1
        have hgood_t := (stageSeq m).hgood jn z b L hnL v
        have hidx : ∀ i : Fin Qn,
            ((s0 + (t : ℕ) * Qn + (i : ℕ) : ℕ) : ℤ) = b * (Qn : ℤ) - (r0 : ℤ) + (i : ℤ) := by
          intro i
          have hr0_lt : r0 < Qn := Nat.mod_lt _ hQn_pos
          dsimp [b, s0]
          split_ifs with h0
          · rw [h0]; simp
          · have hmod : ((Qn - r0 : ℕ) : ℤ) % (Qn : ℤ) = (Qn - r0 : ℕ) :=
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
            push_cast
            rw [hmod, Nat.cast_sub hr0_lt.le]
            ring
        have hwf_eq : wordFreq Qn L (fun i : Fin Qn => (stageSeq m).Φ z ((s0 + (t : ℕ) * Qn + (i : ℕ) : ℕ) : ℤ)) v =
            wordFreq ((stageSeq m).Qs jn) L
              (fun i : Fin ((stageSeq m).Qs jn) =>
                (stageSeq m).Φ z (b * ((stageSeq m).Qs jn : ℤ) - ((((stageSeq m).r z : ℕ) % (stageSeq m).Qs jn : ℕ) : ℤ) + (i : ℤ))) v := by
          refine wordFreq_congr hQs_eq.symm _ _ (fun i => ?_) v
          congr 1
          rw [hidx i]
          simp only [r0, hQs_eq]
        rw [hwf_eq, ← hδs_eq]
        simpa [c, hμs_eq] using hgood_t
      have h_birk := birkhoff_avg_bound_from_good_blocks Qn L M hQn_pos hM2 ((stageSeq m).Φ z) v
        c ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) hc0 hc1 s0 hs0 hblocks
      have hLQ : (L : ℝ) / (Qn : ℝ) ≤ (L : ℝ) / ((2 : ℝ) ^ (n + 1) : ℝ) := by
        gcongr
        exact_mod_cast hQn_ge
      calc |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (cyl L v).indicator (1 : ShiftSpace → ℝ)
              (leftShift^[k] ((stageSeq m).Φ z))) - (ν (cyl L v)).toReal|
          ≤ |(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (cyl L v).indicator (1 : ShiftSpace → ℝ)
              (leftShift^[k] ((stageSeq m).Φ z))) - c| + |c - (ν (cyl L v)).toReal| :=
            abs_sub_le _ _ _
        _ ≤ ((1 : ℝ) / (2 : ℝ) ^ (n + 1) + (L : ℝ) / (Qn : ℝ) + 1 / (M : ℝ)) +
            (L : ℝ) * (ε0 / (2 : ℝ) ^ n) := by
            rw [abs_sub_comm c]
            exact add_le_add h_birk hc_dist
        _ ≤ τ / 4 + τ / 4 + τ / 4 + τ / 4 := by linarith
        _ = τ := by ring
    -- Integrate over η
    let avg : ShiftSpace → ℝ := fun y =>
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] y))
    have h_ind_pre : ∀ k : ℕ, (fun y => (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] y)) =
        (leftShift^[k] ⁻¹' cyl L v).indicator (1 : ShiftSpace → ℝ) := by
      intro k; ext y
      by_cases h : leftShift^[k] y ∈ cyl L v <;> simp [Set.indicator, Set.mem_preimage, h]
    have h_int_avg : ∫ y, avg y ∂η = (η (cyl L v)).toReal := by
      dsimp [avg]
      rw [integral_const_mul, integral_finset_sum]
      · have h_each : ∀ k ∈ Finset.range N,
            ∫ y, (cyl L v).indicator (1 : ShiftSpace → ℝ) (leftShift^[k] y) ∂η = (η (cyl L v)).toReal := by
          intro k _
          rw [h_ind_pre k]
          change ∫ y, (leftShift^[k] ⁻¹' cyl L v).indicator (fun _ => (1 : ℝ)) y ∂η = _
          rw [integral_indicator_const (1 : ℝ) ((measurableSet_cyl L v).preimage (measurable_leftShift.iterate k))]
          simp only [Measure.real, smul_eq_mul, mul_one]
          rw [(hη_mp.iterate k).measure_preimage (measurableSet_cyl L v).nullMeasurableSet]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hN_ne : (N : ℝ) ≠ 0 := by positivity
        rw [inv_mul_cancel_left₀ hN_ne]
      · intro k _
        rw [h_ind_pre k]
        exact (integrable_const (1 : ℝ)).indicator ((measurableSet_cyl L v).preimage (measurable_leftShift.iterate k))
    have h_avg_int : Integrable avg η := by
      refine Integrable.const_mul (integrable_finset_sum _ fun k _ => ?_) _
      rw [h_ind_pre k]
      exact (integrable_const (1 : ℝ)).indicator ((measurableSet_cyl L v).preimage (measurable_leftShift.iterate k))
    have h_ae : ∀ᵐ y ∂η, |avg y - (ν (cyl L v)).toReal| ≤ τ := by
      have h_mem : ∀ᵐ y ∂η, y ∈ measureSupport ν := by
        rw [ae_iff]; exact hη_supp
      filter_upwards [h_mem] with y hy
      exact h_unif y hy
    calc |(η (cyl L v)).toReal - (ν (cyl L v)).toReal|
        = |∫ y, (avg y - (ν (cyl L v)).toReal) ∂η| := by
          rw [integral_sub h_avg_int (integrable_const _), h_int_avg, integral_const]
          simp [Measure.real]
      _ ≤ ∫ y, |avg y - (ν (cyl L v)).toReal| ∂η := abs_integral_le_integral_abs
      _ ≤ ∫ _y, τ ∂η := by
          refine integral_mono_ae (h_avg_int.sub (integrable_const _)).abs (integrable_const τ) h_ae
      _ = τ := by simp [Measure.real]
  exact ⟨ν, hν_strict, h_dbar_lt⟩

end OMA.P_mo_85984

theorem OMA.solution : type_of% @OMA.S_mo_85984.main :=
  OMA.P_mo_85984.main_proof
