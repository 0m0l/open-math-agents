import OMAStatements.S_mo_397016

open OMA.S_mo_397016
open Set MeasureTheory

namespace OMA.P_mo_397016

theorem ap_of_finite {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ∀ (s : Finset X) (δ : ℝ), 0 < δ →
      ∃ U : X →L[ℝ] X, Module.Finite ℝ (LinearMap.range U.toLinearMap) ∧
        (∀ x, ‖U x‖ ≤ ‖x‖) ∧ ∀ x ∈ s, ‖x - U x‖ ≤ δ) : HasAP X := by
  classical
  intro K hK
  have H (n : ℕ) : ∃ U : X →L[ℝ] X, Module.Finite ℝ (LinearMap.range U.toLinearMap) ∧
      ∀ x ∈ K, ‖x - U x‖ ≤ 1 / (n + 1 : ℝ) := by
    let δ : ℝ := 1 / (3 * (n + 1 : ℝ))
    have hd : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨t, _, ht, hcov⟩ := hK.finite_cover_balls hd
    obtain ⟨U, hf, hU, happrox⟩ := h ht.toFinset δ hd
    refine ⟨U, hf, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    have hh : ‖x - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hxy
    have he := happrox y (ht.mem_toFinset.mpr hy)
    have hu := hU (x - y)
    rw [map_sub] at hu
    calc
      ‖x - U x‖ = ‖(x - y) + (y - U y) - (U x - U y)‖ := by congr 1; abel
      _ ≤ ‖(x - y) + (y - U y)‖ + ‖U x - U y‖ := norm_sub_le _ _
      _ ≤ 3 * δ := by linarith [norm_add_le (x-y) (y-U y)]
      _ = _ := by dsimp [δ]; field_simp
  choose U hf hu using H
  refine ⟨U, hf, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn x hx => (hu n x hx).trans ?_⟩
  refine le_trans ?_ hN.le
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ hn

theorem ap_bcf (A : Type) [MetricSpace A] [CompactSpace A] :
    HasAP (BoundedContinuousFunction A ℝ) := by
  classical
  apply ap_of_finite
  intro s δ hd
  let B (a : A) := ⋂ f : s, {x : A | ‖f.val x - f.val a‖ < δ}
  have ho (a : A) : IsOpen (B a) :=
    isOpen_iInter_of_finite fun f => isOpen_lt ((f.val.continuous.sub continuous_const).norm) continuous_const
  have hc (a : A) : a ∈ B a := by simp [B, hd]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover B ho
    (fun a _ => mem_iUnion.mpr ⟨a, hc a⟩)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t => B i.val) (fun i => ho i.val) (by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩)
  let w (i : t) := BoundedContinuousFunction.mkOfCompact (ρ i)
  let U := ∑ i : t, (BoundedContinuousFunction.evalCLM (β := ℝ) ℝ i.val).smulRight (w i)
  have hsum (f : BoundedContinuousFunction A ℝ) (x : A) :
      U f x = ∑ i : t, f i.val * ρ i x := by
    simp [U, w, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hρsum (x : A) : ∑ i : t, ρ i x = 1 := ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  refine ⟨U, ?_, ?_, ?_⟩
  · haveI := Module.Finite.span_of_finite ℝ (finite_range w)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ (range w))
    rintro _ ⟨f, rfl⟩
    change U f ∈ _
    simp only [U, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
  · intro f
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro x
    rw [hsum]
    calc
      ‖∑ i : t, f i.val * ρ i x‖ ≤ ∑ i : t, ‖f i.val * ρ i x‖ := norm_sum_le _ _
      _ ≤ ∑ i : t, ‖f‖ * ρ i x := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg i x)]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (ρ.nonneg i x)
      _ = ‖f‖ := by rw [← Finset.mul_sum, hρsum, mul_one]
  · intro f hf
    apply (BoundedContinuousFunction.norm_le hd.le).mpr
    intro x
    change ‖f x - U f x‖ ≤ δ
    rw [hsum, ← mul_one (f x), ← hρsum x, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i : t, (f x * ρ i x - f i.val * ρ i x)‖ ≤ ∑ i : t, ‖f x * ρ i x - f i.val * ρ i x‖ := norm_sum_le _ _
      _ ≤ ∑ i : t, δ * ρ i x := Finset.sum_le_sum fun i _ => by
        by_cases hz : ρ i x = 0
        · simp [hz]
        have hx : x ∈ B i.val := hρ i (subset_closure hz)
        rw [← sub_mul, norm_mul, Real.norm_of_nonneg (ρ.nonneg i x)]
        exact mul_le_mul_of_nonneg_right (le_of_lt (mem_iInter.mp hx ⟨f, hf⟩)) (ρ.nonneg i x)
      _ = δ := by rw [← Finset.mul_sum, hρsum, mul_one]

theorem ap_lp {A : Type} [m0 : MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) : HasAP (Lp ℝ p μ) := by
  classical
  apply ap_of_finite
  intro s δ hd
  have h1 : 1 ≤ p := Fact.out
  choose g hg using fun i : s => (Lp.simpleFunc.denseRange hp).exists_dist_lt i.val (show 0 < δ / 2 by positivity)
  let v (i : s) := Lp.simpleFunc.toSimpleFunc (g i)
  let I := (i : s) → Set.range (v i)
  letI (i : s) : Finite (Set.range (v i)) := (v i).finite_range.to_subtype
  letI : MeasurableSpace I := ⊤
  letI : Fintype I := Fintype.ofFinite _
  let q : A → I := fun x i => ⟨v i x, mem_range_self x⟩
  have hq : Measurable q := by
    intro b _
    rw [show b = ⋃ z : b, {z.val} by ext; simp, preimage_iUnion]
    apply MeasurableSet.iUnion
    intro z
    rw [show q ⁻¹' {z.val} = ⋂ i : s, (v i) ⁻¹' { (z.val i).val } by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      constructor
      · intro h i
        exact congrArg (fun k : I => (k i).val) h
      · intro h
        exact funext fun i => Subtype.ext (h i)]
    exact MeasurableSet.iInter fun i => (v i).measurableSet_fiber _
  let Q : @SimpleFunc A m0 I := ⟨q, fun z => hq (by trivial), Set.toFinite _⟩
  let P (c : I → ℝ) := (Q.map c).memLp_of_isFiniteMeasure p μ
  let V : (I → ℝ) →ₗ[ℝ] Lp ℝ p μ :=
    { toFun := fun c => (P c).toLp (Q.map c)
      map_add' := fun c d => by rw [← MemLp.toLp_add]; apply MemLp.toLp_congr; exact Filter.EventuallyEq.rfl
      map_smul' := fun c f => by rw [← MemLp.toLp_const_smul]; apply MemLp.toLp_congr; exact Filter.EventuallyEq.rfl }
  let m := (⊤ : MeasurableSpace I).comap q
  letI : MeasurableSpace A := m0
  have hm : m ≤ m0 := hq.comap_le
  let H (f : Lp ℝ p μ) := (Lp.memLp f).condExp (m := m) h1
  let L : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ :=
    { toFun := fun f => (H f).toLp (μ[f | m])
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact (condExp_congr_ae (Lp.coeFn_add f g)).trans
          (condExp_add ((Lp.memLp f).integrable h1) ((Lp.memLp g).integrable h1) m)
      map_smul' := fun c f => by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact (condExp_congr_ae (Lp.coeFn_smul c f)).trans (condExp_smul c f m) }
  have hL (f : Lp ℝ p μ) : ‖L f‖ ≤ ‖f‖ := by
    change ‖(H f).toLp (μ[f | m])‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_condExp_le_eLpNorm _ h1)
  let U := L.mkContinuous 1 (by simpa using hL)
  refine ⟨U, ?_, hL, ?_⟩
  · apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range V)
    rintro _ ⟨f, rfl⟩
    obtain ⟨c, _, hc⟩ := (stronglyMeasurable_condExp (m := m) (μ := μ) (f := (f : A → ℝ))).exists_eq_measurable_comp
    exact ⟨c, MemLp.toLp_congr (P c) (H f) (Filter.EventuallyEq.of_eq hc.symm)⟩
  · intro f hf
    let i : s := ⟨f, hf⟩
    have ha : StronglyMeasurable[m] (v i : A → ℝ) := by
      apply Measurable.stronglyMeasurable
      intro b hb
      exact ⟨{z : I | (z i).val ∈ b}, trivial, rfl⟩
    have hfix : U (g i : Lp ℝ p μ) = g i := by
      change (H _).toLp _ = _
      apply Lp.ext
      apply (MemLp.coeFn_toLp (H (g i))).trans
      have he := Lp.simpleFunc.toSimpleFunc_eq_toFun (g i)
      exact ((condExp_congr_ae he.symm).trans (Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable hm ha ((Lp.simpleFunc.memLp (g i)).integrable h1)))).trans he
    have hh : ‖f - (g i : Lp ℝ p μ)‖ < δ / 2 := by simpa [dist_eq_norm] using hg i
    have hu := hL (f - (g i : Lp ℝ p μ))
    change ‖U (f - (g i : Lp ℝ p μ))‖ ≤ _ at hu
    rw [map_sub, hfix] at hu
    calc
      ‖f - U f‖ = ‖(f - (g i : Lp ℝ p μ)) - (U f - (g i : Lp ℝ p μ))‖ := by congr 1; abel
      _ ≤ δ := by linarith [norm_sub_le (f - (g i : Lp ℝ p μ)) (U f - (g i : Lp ℝ p μ))]

end OMA.P_mo_397016

theorem OMA.solution : type_of% @OMA.S_mo_397016.main := by
  intro d Ω ho hb
  haveI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
  haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact ⟨OMA.P_mo_397016.ap_bcf _, fun p _ hp => OMA.P_mo_397016.ap_lp _ p hp⟩
