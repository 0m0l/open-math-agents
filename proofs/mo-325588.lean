import OMAStatements.S_mo_325588

/-!
# Disproof of MO 325588: Uniqueness of embeddings into compact Kahler manifolds

Source: https://mathoverflow.net/questions/325588

Counterexamples for the compact real-analytic Riemannian 1-manifold `X1 = S^1 = ℝ ⧸ (2πℤ)` with the
standard Euclidean metric:
1. Refuting `GermUniqueness`: embed `X1` as the fixed-point locus of complex conjugation in the
   rhombic complex 1-torus `T2 = ℂ ⧸ Λ` (`Λ = {((2m+n)π + nπi) | m, n ∈ ℤ}`) equipped with two
   distinct Kahler metrics, the flat metric `G₁ = euclC` (`E_flat`) and the curved metric
   `G₂([z]) = (1 + sin²(z.im)) • euclC` (`E_curved`). Both pull back to the Euclidean metric on
   `X1`, yet any holomorphic isometric germ around `0` lifts to `F(z) = F(0) ± z`, forcing
   `1 + sin²(δ/2) = 1`, contradiction.
2. Refuting `CompactGlobalUniqueness`: compare `E_flat` in `T2` with the Fubini-Study embedding
   `E_sphere` of `X1` as the unit circle `{|z| = 1}` in `P1 = OnePoint ℂ` (fixed-point locus of
   `z ↦ (star z)⁻¹`). Every continuous map `P1 → S^1` lifts continuously to `ℝ`, whereas
   `q([z]) = exp((z.re - z.im) * I)` on `T2` has nonzero winding along `t ↦ [t]`, so `P1` and `T2`
   are not homeomorphic.
-/

namespace MO325588Proof

open OMA.S_mo_325588
open scoped Manifold Topology BigOperators OnePoint

/-! ### Section 1: Universal 1D complex alternating 3-form vanishing & chart helpers -/

private lemma extChartAt_self_coe {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (x : M) :
    (extChartAt 𝓘(ℝ, E) x : M → E) = chartAt E x := by
  ext y; rfl

private lemma extChartAt_self_symm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (x : M) :
    ((extChartAt 𝓘(ℝ, E) x).symm : E → M) = (chartAt E x).symm := by
  ext y; rfl

private lemma hasMFDerivAt_of_chart {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} {L : E →L[ℝ] F}
    (hc : ContinuousAt f x)
    (hd : HasFDerivAt (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) L (chartAt E x x)) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x L := by
  refine ⟨hc, ?_⟩
  rw [writtenInExtChartAt, extChartAt_self_coe, extChartAt_self_symm,
    modelWithCornersSelf_coe, Set.range_id]
  exact hd.hasFDerivWithinAt

private lemma contMDiffAt_of_chart {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M}
    (hc : ContinuousAt f x)
    (hd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (chartAt F (f x) ∘ f ∘ (chartAt E x).symm)
      (chartAt E x x)) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) (⊤ : WithTop ℕ∞) f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  rw [extChartAt_self_coe, extChartAt_self_symm, modelWithCornersSelf_coe, Set.range_id]
  exact hd.contDiffWithinAt

private lemma alt3_complexModel1_eq_zero
    (α : ContinuousAlternatingMap ℝ (ComplexModel 1) ℝ (Fin 3)) : α = 0 := by
  ext v
  -- Every 3 vectors in the 2-dimensional real space `ComplexModel 1` are linearly dependent.
  have hdim : Module.finrank ℝ (ComplexModel 1) < Fintype.card (Fin 3) := by
    rw [Module.finrank_pi_fintype, Fintype.card_fin]
    simp [Complex.finrank_real_complex]
  have hdep : ¬ LinearIndependent ℝ v := fun hli => by
    have hle := hli.fintype_card_le_finrank
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨c, hsum, i₀, hci₀⟩
  have hvi₀ : v i₀ = ∑ j ∈ Finset.univ.erase i₀, (-(c j / c i₀)) • v j := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ i₀)
    rw [hsum] at hsplit
    have h1 : c i₀ • v i₀ = - ∑ j ∈ Finset.univ.erase i₀, c j • v j :=
      eq_neg_of_add_eq_zero_left hsplit
    have h2 : v i₀ = (c i₀)⁻¹ • (c i₀ • v i₀) := by
      rw [smul_smul, inv_mul_cancel₀ hci₀, one_smul]
    rw [h2, h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    ring
  have hupd : Function.update v i₀ (v i₀) = v := Function.update_eq_self i₀ v
  calc
    α v = α (Function.update v i₀ (∑ j ∈ Finset.univ.erase i₀, (-(c j / c i₀)) • v j)) := by
      rw [← hvi₀, hupd]
    _ = ∑ j ∈ Finset.univ.erase i₀, α (Function.update v i₀ ((-(c j / c i₀)) • v j)) := by
      exact α.toAlternatingMap.map_update_sum (Finset.univ.erase i₀) i₀ _ v
    _ = ∑ j ∈ Finset.univ.erase i₀, (-(c j / c i₀)) • α (Function.update v i₀ (v j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact α.toAlternatingMap.map_update_smul v i₀ (-(c j / c i₀)) (v j)
    _ = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hz : α (Function.update v i₀ (v j)) = 0 := by
        refine α.map_eq_zero_of_eq (Function.update v i₀ (v j)) (i := i₀) (j := j) ?_ hne.symm
        simp [hne]
      rw [hz, smul_zero]

/-! ### Section 2: Standard Euclidean inner products on `RealModel 1` and `ComplexModel 1` -/

private noncomputable def euclR : RealModel 1 →L[ℝ] RealModel 1 →L[ℝ] ℝ :=
  let e0 : RealModel 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  (ContinuousLinearMap.mul ℝ ℝ).comp e0 |>.flip.comp e0 |>.flip

private lemma euclR_apply (v w : RealModel 1) : euclR v w = v 0 * w 0 := rfl

private noncomputable def euclC : ComplexModel 1 →L[ℝ] ComplexModel 1 →L[ℝ] ℝ :=
  let e0 : ComplexModel 1 →L[ℝ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
  let re0 : ComplexModel 1 →L[ℝ] ℝ := Complex.reCLM.comp e0
  let im0 : ComplexModel 1 →L[ℝ] ℝ := Complex.imCLM.comp e0
  let m := ContinuousLinearMap.mul ℝ ℝ
  ((m.comp re0).flip.comp re0).flip + ((m.comp im0).flip.comp im0).flip

private lemma euclC_apply (v w : ComplexModel 1) :
    euclC v w = (v 0).re * (w 0).re + (v 0).im * (w 0).im := rfl

private lemma euclC_symm (v w : ComplexModel 1) : euclC v w = euclC w v := by
  simp only [euclC_apply]; ring

private lemma euclC_pos (v : ComplexModel 1) (hv : v ≠ 0) : 0 < euclC v v := by
  rw [euclC_apply]
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hv
    ext i
    fin_cases i
    exact h
  have hnorm : 0 < Complex.normSq (v 0) := Complex.normSq_pos.mpr hv0
  rw [Complex.normSq_apply] at hnorm
  exact hnorm

private lemma euclC_hermitian (v w : ComplexModel 1) :
    euclC (Complex.I • v) (Complex.I • w) = euclC v w := by
  simp only [euclC_apply, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
  ring

private lemma euclC_conj (v w : ComplexModel 1) :
    euclC (fun i => star (v i)) (fun i => star (w i)) = euclC v w := by
  simp only [euclC_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma euclC_mul_complex (c : ℂ) (v w : ComplexModel 1) :
    euclC (fun i => c * v i) (fun i => c * w i) = Complex.normSq c * euclC v w := by
  simp only [euclC_apply, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma contDiff_smul_euclC {f : ComplexModel 1 → ℝ}
    (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z => f z • euclC) := by
  have : IsBoundedSMul ℝ (ComplexModel 1 →L[ℝ] ComplexModel 1 →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ (ComplexModel 1 →L[ℝ] ComplexModel 1 →L[ℝ] ℝ) _
      ContinuousLinearMap.toNormedAddCommGroup.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  exact hf.smul_const euclC

/-! ### Section 3: Compact real-analytic circle `S1 = ℝ ⧸ (2π ℤ)` -/

private noncomputable def twoPiZ : AddSubgroup ℝ :=
  AddSubgroup.zmultiples (2 * Real.pi)

private abbrev S1 : Type := ℝ ⧸ twoPiZ

private noncomputable abbrev qS1 : ℝ → S1 := QuotientAddGroup.mk

private lemma mem_twoPiZ_iff (x : ℝ) : x ∈ twoPiZ ↔ ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  simp only [twoPiZ, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, eq_comm]

private lemma twoPiZ_discrete {x : ℝ} (hx : x ∈ twoPiZ) (habs : |x| < 2 * Real.pi) : x = 0 := by
  rcases (mem_twoPiZ_iff x).mp hx with ⟨k, rfl⟩
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
  have hk : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hlt : |k| < 1 := by exact_mod_cast hk
    have := abs_lt.mp hlt
    omega
  simp [hk0]

private lemma twoPiZ_isClosed : IsClosed (twoPiZ : Set ℝ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx' : x ∉ twoPiZ := hx
  -- Every point outside `2πℤ` lies strictly between two consecutive multiples of `2π`.
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : (k : ℝ) * (2 * Real.pi) ≤ x := by
    have := Int.floor_le (x / (2 * Real.pi))
    exact (le_div_iff₀ hpi).mp this
  have hhi : x < ((k : ℝ) + 1) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one (x / (2 * Real.pi))
    exact (div_lt_iff₀ hpi).mp this
  have hlo_lt : (k : ℝ) * (2 * Real.pi) < x := by
    refine lt_of_le_of_ne hlo fun heq => hx' ?_
    exact (mem_twoPiZ_iff x).mpr ⟨k, heq.symm⟩
  let δ := min (x - (k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) - x)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun y hy hy_mem => ?_⟩
  rcases (mem_twoPiZ_iff y).mp hy_mem with ⟨m, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have h1 : (k : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
    have := (abs_lt.mp hy).1
    have := min_le_left (x - (k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) - x)
    linarith
  have h2 : (m : ℝ) * (2 * Real.pi) < ((k : ℝ) + 1) * (2 * Real.pi) := by
    have := (abs_lt.mp hy).2
    have := min_le_right (x - (k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi) - x)
    linarith
  have hm1 : (k : ℝ) < (m : ℝ) := by nlinarith
  have hm2 : (m : ℝ) < (k : ℝ) + 1 := by nlinarith
  have hm1' : k < m := by exact_mod_cast hm1
  have hm2' : m < k + 1 := by exact_mod_cast hm2
  omega

private instance instT2S1 : T2Space S1 := by
  have : T1Space S1 := QuotientAddGroup.t1Space_iff.mpr twoPiZ_isClosed
  infer_instance

private instance instCompactS1 : CompactSpace S1 := by
  refine ⟨?_⟩
  have hsurj : Set.univ = qS1 '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext p
    simp only [Set.mem_univ, Set.mem_image, Set.mem_Icc, true_iff]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    refine ⟨x - (k : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ hpi).mp (Int.floor_le (x / (2 * Real.pi)))
      linarith
    · have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      linarith
    · change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
      rw [QuotientAddGroup.eq]
      have : -(x - (k : ℝ) * (2 * Real.pi)) + x = (k : ℝ) * (2 * Real.pi) := by ring
      rw [this]
      exact (mem_twoPiZ_iff _).mpr ⟨k, rfl⟩
  rw [hsurj]
  exact isCompact_Icc.image continuous_quot_mk

private instance instConnectedS1 : ConnectedSpace S1 :=
  QuotientAddGroup.mk_surjective.connectedSpace continuous_quot_mk

/-- Local chart on `S1` centered at `r : ℝ`, mapping `qS1 '' (r - 1, r + 1)` to `B(r, 1)`. -/
private noncomputable def s1Chart (r : ℝ) : OpenPartialHomeomorph S1 (RealModel 1) := by
  classical
  let U : Set ℝ := Metric.ball r 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hinj : Set.InjOn qS1 U := by
    intro a ha b hb hab
    have hsub : -a + b ∈ twoPiZ := QuotientAddGroup.eq.mp hab
    have hlt : |-a + b| < 2 * Real.pi := by
      rw [Metric.mem_ball, Real.dist_eq] at ha hb
      have h1 : |-a + b| ≤ |b - r| + |a - r| := by
        have : -a + b = (b - r) - (a - r) := by ring
        rw [this]
        exact abs_sub _ _
      linarith [Real.pi_gt_three]
    have hz := twoPiZ_discrete hsub hlt
    linarith
  let eR : OpenPartialHomeomorph ℝ S1 :=
    { toFun := qS1
      invFun := fun p =>
        if h : p ∈ qS1 '' U then Classical.choose h else r
      source := U
      target := qS1 '' U
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := fun p hp => by
        simp only [hp, dite_true]
        exact (Classical.choose_spec hp).1
      left_inv' := fun x hx => by
        have hp : qS1 x ∈ qS1 '' U := ⟨x, hx, rfl⟩
        simp only [hp, dite_true]
        exact hinj (Classical.choose_spec hp).1 hx (Classical.choose_spec hp).2
      right_inv' := fun p hp => by
        simp only [hp, dite_true]
        exact (Classical.choose_spec hp).2
      open_source := hU_open
      open_target := QuotientAddGroup.isOpenMap_coe U hU_open
      continuousOn_toFun := continuous_quot_mk.continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        rw [continuous_iff_continuousAt]
        intro ⟨p, hp⟩
        rw [Metric.continuousAt_iff']
        intro ε hε
        let x₀ := Classical.choose hp
        have hx₀U : x₀ ∈ U := (Classical.choose_spec hp).1
        have hx₀q : qS1 x₀ = p := (Classical.choose_spec hp).2
        let V : Set ℝ := U ∩ Metric.ball x₀ ε
        have hV_open : IsOpen V := hU_open.inter Metric.isOpen_ball
        have hqV_open : IsOpen (qS1 '' V) := QuotientAddGroup.isOpenMap_coe V hV_open
        have hp_mem : p ∈ qS1 '' V := ⟨x₀, ⟨hx₀U, Metric.mem_ball_self hε⟩, hx₀q⟩
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Subtype.val ⁻¹' (qS1 '' V),
          (hqV_open.preimage continuous_subtype_val).mem_nhds hp_mem, fun ⟨q, hq⟩ hqV => ?_⟩
        rcases hqV with ⟨y, ⟨hyU, hyB⟩, rfl⟩
        have hval : (if h : qS1 y ∈ qS1 '' U then Classical.choose h else r) = y := by
          simp only [hq, dite_true]
          exact hinj (Classical.choose_spec hq).1 hyU (Classical.choose_spec hq).2
        have hval0 : (if h : p ∈ qS1 '' U then Classical.choose h else r) = x₀ := by
          simp only [hp, dite_true]; rfl
        change dist (if h : qS1 y ∈ qS1 '' U then Classical.choose h else r)
          (if h : p ∈ qS1 '' U then Classical.choose h else r) < ε
        rw [hval, hval0]
        exact hyB }
  let eqv : ℝ ≃ₜ RealModel 1 := Homeomorph.funUnique (Fin 1) ℝ |>.symm
  exact eR.symm.trans eqv.toOpenPartialHomeomorph

private lemma s1Chart_symm_apply (r : ℝ) (v : RealModel 1) :
    (s1Chart r).symm v = qS1 (v 0) := rfl

private lemma s1Chart_mem_target {r : ℝ} {v : RealModel 1} (hv : dist (v 0) r < 1) :
    v ∈ (s1Chart r).target :=
  ⟨Set.mem_univ _, hv⟩

private lemma s1Chart_apply_qS1 (r x : ℝ) (hx : dist x r < 1) :
    s1Chart r (qS1 x) = fun _ => x := by
  have hx' : (fun _ : Fin 1 => x) ∈ (s1Chart r).target := s1Chart_mem_target hx
  have := (s1Chart r).right_inv hx'
  simpa only [s1Chart_symm_apply] using this

private noncomputable def s1Rep (p : S1) : ℝ :=
  Classical.choose (QuotientAddGroup.mk_surjective p)

private lemma qS1_s1Rep (p : S1) : qS1 (s1Rep p) = p :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective p)

private noncomputable instance instChartedS1 : ChartedSpace (RealModel 1) S1 where
  atlas := Set.range s1Chart
  chartAt p := s1Chart (s1Rep p)
  mem_chart_source p := ⟨⟨s1Rep p, Metric.mem_ball_self zero_lt_one, qS1_s1Rep p⟩, trivial⟩
  chart_mem_atlas p := ⟨s1Rep p, rfl⟩

private lemma s1Chart_transition_locally_add (r₁ r₂ : ℝ) (v₀ : RealModel 1)
    (hv₀ : v₀ ∈ ((s1Chart r₁).symm.trans (s1Chart r₂)).source) :
    ∃ c : RealModel 1, ∀ᶠ v in 𝓝 v₀,
      ((s1Chart r₁).symm.trans (s1Chart r₂)) v = v + c := by
  have hopen : IsOpen ((s1Chart r₁).symm.trans (s1Chart r₂)).source :=
    ((s1Chart r₁).symm.trans (s1Chart r₂)).open_source
  let F := (s1Chart r₁).symm.trans (s1Chart r₂)
  let c : RealModel 1 := F v₀ - v₀
  refine ⟨c, ?_⟩
  have hcont : ContinuousAt (fun v => F v - v) v₀ :=
    (F.continuousAt hv₀).sub continuousAt_id
  have hball : ∀ᶠ v in 𝓝 v₀, dist (F v - v) c < 2 * Real.pi := by
    exact hcont.eventually (Metric.ball_mem_nhds c (by positivity))
  have hsrc : ∀ᶠ v in 𝓝 v₀, v ∈ F.source := hopen.mem_nhds hv₀
  filter_upwards [hball, hsrc] with v hvdist hvsrc
  have hq1 : qS1 (F v 0) = qS1 (v 0) := by
    have hmem : (s1Chart r₁).symm v ∈ (s1Chart r₂).source := hvsrc.2
    have h := (s1Chart r₂).left_inv hmem
    simpa only [F, OpenPartialHomeomorph.trans_apply, s1Chart_symm_apply] using h
  have hq0 : qS1 (F v₀ 0) = qS1 (v₀ 0) := by
    have hmem : (s1Chart r₁).symm v₀ ∈ (s1Chart r₂).source := hv₀.2
    have h := (s1Chart r₂).left_inv hmem
    simpa only [F, OpenPartialHomeomorph.trans_apply, s1Chart_symm_apply] using h
  have hmem1 : -(v 0) + F v 0 ∈ twoPiZ := QuotientAddGroup.eq.mp hq1.symm
  have hmem0 : -(v₀ 0) + F v₀ 0 ∈ twoPiZ := QuotientAddGroup.eq.mp hq0.symm
  have hdiff_mem : (F v 0 - v 0) - (F v₀ 0 - v₀ 0) ∈ twoPiZ := by
    have : (F v 0 - v 0) - (F v₀ 0 - v₀ 0) = (-(v 0) + F v 0) - (-(v₀ 0) + F v₀ 0) := by ring
    rw [this]
    exact twoPiZ.sub_mem hmem1 hmem0
  have habs : |(F v 0 - v 0) - (F v₀ 0 - v₀ 0)| < 2 * Real.pi := by
    have h0 : dist ((F v - v) 0) (c 0) ≤ dist (F v - v) c := dist_le_pi_dist _ _ 0
    rw [Real.dist_eq] at h0
    exact lt_of_le_of_lt h0 hvdist
  have hzero := twoPiZ_discrete hdiff_mem habs
  ext i
  fin_cases i
  change F v 0 = v 0 + (F v₀ 0 - v₀ 0)
  linarith

private instance instManifoldS1 :
    IsManifold 𝓘(ℝ, RealModel 1) (⊤ : WithTop ℕ∞) S1 := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rcases he with ⟨r₁, rfl⟩
  rcases he' with ⟨r₂, rfl⟩
  intro v₀ hv₀
  rcases s1Chart_transition_locally_add r₁ r₂ v₀ hv₀.1 with ⟨c, hfc⟩
  have hca : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun v : RealModel 1 => v + c) v₀ :=
    contDiffAt_id.add contDiffAt_const
  exact (hca.congr_of_eventuallyEq hfc).contDiffWithinAt

private lemma mfderiv_s1Chart_symm (r : ℝ) (v : RealModel 1) (hv : v ∈ (s1Chart r).target) :
    mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, RealModel 1) (s1Chart r).symm v =
      ContinuousLinearMap.id ℝ (RealModel 1) := by
  have hsrc : v ∈ ((s1Chart r).symm.trans (chartAt (RealModel 1) ((s1Chart r).symm v))).source :=
    ⟨hv, mem_chart_source (RealModel 1) ((s1Chart r).symm v)⟩
  rcases s1Chart_transition_locally_add r (s1Rep ((s1Chart r).symm v)) v hsrc with ⟨c, hfc⟩
  have hfd : HasFDerivAt (fun u : RealModel 1 => u + c)
      (ContinuousLinearMap.id ℝ (RealModel 1)) v :=
    (hasFDerivAt_id v).add_const c
  have hfd' : HasFDerivAt
      ((chartAt (RealModel 1) ((s1Chart r).symm v)) ∘ (s1Chart r).symm)
      (ContinuousLinearMap.id ℝ (RealModel 1)) v :=
    hfd.congr_of_eventuallyEq hfc
  have hmd : HasMFDerivAt 𝓘(ℝ, RealModel 1) 𝓘(ℝ, RealModel 1) (s1Chart r).symm v
      (ContinuousLinearMap.id ℝ (RealModel 1)) :=
    hasMFDerivAt_of_chart ((s1Chart r).symm.continuousAt hv) hfd'
  exact hmd.mfderiv

private noncomputable def X1 : CompactRealAnalyticRiem 1 where
  X := S1
  instTop := inferInstance
  instT2 := inferInstance
  instCompact := inferInstance
  instConnected := inferInstance
  instChart := instChartedS1
  instMan := instManifoldS1
  g := fun _ => euclR
  g_symm := fun _ v w => by simp [euclR_apply, mul_comm]
  g_pos := fun _ v hv => by
    rw [euclR_apply]
    have hv0 : v 0 ≠ 0 := by
      intro h; apply hv; ext i; fin_cases i; exact h
    exact mul_self_pos.mpr hv0
  g_analytic := fun e he => by
    rcases he with ⟨r, rfl⟩
    have hconst : ContDiffOn ℝ (⊤ : WithTop ℕ∞)
        (fun _ : RealModel 1 => euclR) (s1Chart r).target := contDiffOn_const
    refine hconst.congr fun y hy => ?_
    simp only [realMetricChart, mfderiv_s1Chart_symm r y hy]
    ext v w
    rfl

/-! ### Section 4: Compact rhombic complex 1-torus `T2 = ℂ ⧸ Λ` -/

private noncomputable def rhoLattice : AddSubgroup ℂ where
  carrier := {z : ℂ | ∃ m n : ℤ,
    z = ((((2 * m + n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) +
        (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    push_cast
    ring

private abbrev T2 : Type := ℂ ⧸ rhoLattice

private noncomputable abbrev qT2 : ℂ → T2 := QuotientAddGroup.mk

private lemma rhoLattice_discrete {z : ℂ} (hz : z ∈ rhoLattice) (hnorm : ‖z‖ < Real.pi) :
    z = 0 := by
  rcases hz with ⟨m, n, rfl⟩
  have him : (((((2 * m + n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) +
      (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I).im = (n : ℝ) * Real.pi := by simp
  have h1 : |(n : ℝ) * Real.pi| < Real.pi := by
    calc |(n : ℝ) * Real.pi| =
          |(((((2 * m + n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) +
            (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I).im| := by rw [him]
      _ ≤ ‖((((2 * m + n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) +
            (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I‖ :=
          Complex.abs_im_le_norm _
      _ < Real.pi := hnorm
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  have hn0 : n = 0 := by
    have : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hlt : |n| < 1 := by exact_mod_cast this
    have := abs_lt.mp hlt
    omega
  subst hn0
  have h2 : |((2 * m : ℤ) : ℝ) * Real.pi| < Real.pi := by
    calc |((2 * m : ℤ) : ℝ) * Real.pi| =
          |(((((2 * m + (0 : ℤ) : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) +
            ((((0 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I).re| := by simp
      _ ≤ ‖((((2 * m + (0 : ℤ) : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) +
            ((((0 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I‖ :=
          Complex.abs_re_le_norm _
      _ < Real.pi := hnorm
  rw [abs_mul, abs_of_pos Real.pi_pos] at h2
  have hm0 : m = 0 := by
    have : |((2 * m : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hlt : |2 * m| < 1 := by exact_mod_cast this
    have := abs_lt.mp hlt
    omega
  subst hm0
  simp

private lemma rhoLattice_isClosed : IsClosed (rhoLattice : Set ℂ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  -- Only finitely many lattice points lie in `B(z, 2π)`; in fact, `B(z, π/2)` contains at most one!
  by_cases hhit : ∃ w ∈ rhoLattice, dist w z < Real.pi / 2
  · rcases hhit with ⟨w, hw, hwd⟩
    have hne : w ≠ z := fun heq => hz (heq ▸ hw)
    have hpos : 0 < dist w z := dist_pos.mpr hne
    refine ⟨min (dist w z) (Real.pi / 2 - dist w z), lt_min hpos (by linarith),
      fun u hu hu_mem => ?_⟩
    rw [Metric.mem_ball] at hu
    have hwu : dist u w < Real.pi := by
      calc dist u w ≤ dist u z + dist z w := dist_triangle u z w
        _ = dist u z + dist w z := by rw [dist_comm z w]
        _ < (Real.pi / 2 - dist w z) + dist w z := by
            linarith [lt_of_lt_of_le hu (min_le_right _ _)]
        _ = Real.pi / 2 := by ring
        _ < Real.pi := by linarith [Real.pi_pos]
    have hsub : u - w ∈ rhoLattice := rhoLattice.sub_mem hu_mem hw
    have hzero : u - w = 0 := rhoLattice_discrete hsub (by simpa [dist_eq_norm] using hwu)
    have huw : u = w := sub_eq_zero.mp hzero
    subst huw
    have := lt_of_lt_of_le hu (min_le_left _ _)
    linarith
  · push Not at hhit
    refine ⟨Real.pi / 2, by positivity, fun u hu hu_mem => ?_⟩
    rw [Metric.mem_ball] at hu
    exact not_le_of_gt hu (hhit u hu_mem)

private instance instT2T2 : T2Space T2 := by
  have : T1Space T2 := QuotientAddGroup.t1Space_iff.mpr rhoLattice_isClosed
  infer_instance

private instance instCompactT2 : CompactSpace T2 := by
  refine ⟨?_⟩
  let K : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) Real.pi)
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hsurj : Set.univ = qT2 '' K := by
    ext p
    simp only [Set.mem_univ, Set.mem_image, true_iff]
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
    let n : ℤ := ⌊z.im / Real.pi⌋
    let z' : ℂ := z - ((n : ℝ) * Real.pi + (n : ℝ) * Real.pi * Complex.I)
    let m : ℤ := ⌊z'.re / (2 * Real.pi)⌋
    let z'' : ℂ := z' - ((2 * m : ℤ) : ℝ) * Real.pi
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hz'im : z'.im = z.im - (n : ℝ) * Real.pi := by simp [z']
    have hz''im : z''.im = z.im - (n : ℝ) * Real.pi := by simp [z'', hz'im]
    have hz''re : z''.re = z'.re - (m : ℝ) * (2 * Real.pi) := by
      simp [z'']; ring
    have hmemK : z'' ∈ K := by
      refine ⟨(z''.re, z''.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · rw [hz''re]
        have := (le_div_iff₀ h2pi).mp (Int.floor_le (z'.re / (2 * Real.pi)))
        linarith
      · rw [hz''re]
        have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (z'.re / (2 * Real.pi)))
        linarith
      · rw [hz''im]
        have := (le_div_iff₀ hpi).mp (Int.floor_le (z.im / Real.pi))
        linarith
      · rw [hz''im]
        have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (z.im / Real.pi))
        linarith
      · exact Complex.re_add_im z''
    refine ⟨z'', hmemK, ?_⟩
    change QuotientAddGroup.mk z'' = QuotientAddGroup.mk z
    rw [QuotientAddGroup.eq]
    refine ⟨m, n, ?_⟩
    simp only [z'', z']
    push_cast
    ring
  rw [hsurj]
  exact hK.image continuous_quot_mk

private instance instConnectedT2 : ConnectedSpace T2 :=
  QuotientAddGroup.mk_surjective.connectedSpace continuous_quot_mk

/-- Local chart on `T2` centered at `z₀ : ℂ`, mapping `qT2 '' B(z₀, 1)` to `B(z₀, 1)`. -/
private noncomputable def t2Chart (z₀ : ℂ) : OpenPartialHomeomorph T2 (ComplexModel 1) := by
  classical
  let U : Set ℂ := Metric.ball z₀ 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hinj : Set.InjOn qT2 U := by
    intro a ha b hb hab
    have hsub : -a + b ∈ rhoLattice := QuotientAddGroup.eq.mp hab
    have hlt : ‖-a + b‖ < Real.pi := by
      rw [Metric.mem_ball, dist_eq_norm] at ha hb
      have h1 : ‖-a + b‖ ≤ ‖b - z₀‖ + ‖a - z₀‖ := by
        have : -a + b = (b - z₀) - (a - z₀) := by ring
        rw [this]
        exact norm_sub_le _ _
      linarith [Real.pi_gt_three]
    have hz := rhoLattice_discrete hsub hlt
    linear_combination -hz
  let eC : OpenPartialHomeomorph ℂ T2 :=
    { toFun := qT2
      invFun := fun p =>
        if h : p ∈ qT2 '' U then Classical.choose h else z₀
      source := U
      target := qT2 '' U
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := fun p hp => by
        simp only [hp, dite_true]
        exact (Classical.choose_spec hp).1
      left_inv' := fun x hx => by
        have hp : qT2 x ∈ qT2 '' U := ⟨x, hx, rfl⟩
        simp only [hp, dite_true]
        exact hinj (Classical.choose_spec hp).1 hx (Classical.choose_spec hp).2
      right_inv' := fun p hp => by
        simp only [hp, dite_true]
        exact (Classical.choose_spec hp).2
      open_source := hU_open
      open_target := QuotientAddGroup.isOpenMap_coe U hU_open
      continuousOn_toFun := continuous_quot_mk.continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        rw [continuous_iff_continuousAt]
        intro ⟨p, hp⟩
        rw [Metric.continuousAt_iff']
        intro ε hε
        let x₀ := Classical.choose hp
        have hx₀U : x₀ ∈ U := (Classical.choose_spec hp).1
        have hx₀q : qT2 x₀ = p := (Classical.choose_spec hp).2
        let V : Set ℂ := U ∩ Metric.ball x₀ ε
        have hV_open : IsOpen V := hU_open.inter Metric.isOpen_ball
        have hqV_open : IsOpen (qT2 '' V) := QuotientAddGroup.isOpenMap_coe V hV_open
        have hp_mem : p ∈ qT2 '' V := ⟨x₀, ⟨hx₀U, Metric.mem_ball_self hε⟩, hx₀q⟩
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Subtype.val ⁻¹' (qT2 '' V),
          (hqV_open.preimage continuous_subtype_val).mem_nhds hp_mem, fun ⟨q, hq⟩ hqV => ?_⟩
        rcases hqV with ⟨y, ⟨hyU, hyB⟩, rfl⟩
        have hval : (if h : qT2 y ∈ qT2 '' U then Classical.choose h else z₀) = y := by
          simp only [hq, dite_true]
          exact hinj (Classical.choose_spec hq).1 hyU (Classical.choose_spec hq).2
        have hval0 : (if h : p ∈ qT2 '' U then Classical.choose h else z₀) = x₀ := by
          simp only [hp, dite_true]; rfl
        change dist (if h : qT2 y ∈ qT2 '' U then Classical.choose h else z₀)
          (if h : p ∈ qT2 '' U then Classical.choose h else z₀) < ε
        rw [hval, hval0]
        exact hyB }
  let eqv : ℂ ≃ₜ ComplexModel 1 := Homeomorph.funUnique (Fin 1) ℂ |>.symm
  exact eC.symm.trans eqv.toOpenPartialHomeomorph

private lemma t2Chart_symm_apply (z₀ : ℂ) (v : ComplexModel 1) :
    (t2Chart z₀).symm v = qT2 (v 0) := rfl

private lemma t2Chart_mem_target {z₀ : ℂ} {v : ComplexModel 1} (hv : dist (v 0) z₀ < 1) :
    v ∈ (t2Chart z₀).target :=
  ⟨Set.mem_univ _, hv⟩

private lemma t2Chart_mem_source {z₀ : ℂ} {p : T2} (hp : p ∈ qT2 '' Metric.ball z₀ 1) :
    p ∈ (t2Chart z₀).source :=
  ⟨hp, trivial⟩

private lemma t2Chart_apply_qT2 (z₀ z : ℂ) (hz : dist z z₀ < 1) :
    t2Chart z₀ (qT2 z) = fun _ => z := by
  have hz' : (fun _ : Fin 1 => z) ∈ (t2Chart z₀).target := t2Chart_mem_target hz
  have := (t2Chart z₀).right_inv hz'
  simpa only [t2Chart_symm_apply] using this

private noncomputable def t2Rep (p : T2) : ℂ :=
  Classical.choose (QuotientAddGroup.mk_surjective p)

private lemma qT2_t2Rep (p : T2) : qT2 (t2Rep p) = p :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective p)

private noncomputable instance instChartedT2 : ChartedSpace (ComplexModel 1) T2 where
  atlas := Set.range t2Chart
  chartAt p := t2Chart (t2Rep p)
  mem_chart_source p := ⟨⟨t2Rep p, Metric.mem_ball_self zero_lt_one, qT2_t2Rep p⟩, trivial⟩
  chart_mem_atlas p := ⟨t2Rep p, rfl⟩

private lemma t2Chart_transition_locally_add (z₁ z₂ : ℂ) (v₀ : ComplexModel 1)
    (hv₀ : v₀ ∈ ((t2Chart z₁).symm.trans (t2Chart z₂)).source) :
    ∃ c : ComplexModel 1, ∀ᶠ v in 𝓝 v₀,
      ((t2Chart z₁).symm.trans (t2Chart z₂)) v = v + c := by
  have hopen : IsOpen ((t2Chart z₁).symm.trans (t2Chart z₂)).source :=
    ((t2Chart z₁).symm.trans (t2Chart z₂)).open_source
  let F := (t2Chart z₁).symm.trans (t2Chart z₂)
  let c : ComplexModel 1 := F v₀ - v₀
  refine ⟨c, ?_⟩
  have hcont : ContinuousAt (fun v => F v - v) v₀ :=
    (F.continuousAt hv₀).sub continuousAt_id
  have hball : ∀ᶠ v in 𝓝 v₀, dist (F v - v) c < Real.pi := by
    exact hcont.eventually (Metric.ball_mem_nhds c Real.pi_pos)
  have hsrc : ∀ᶠ v in 𝓝 v₀, v ∈ F.source := hopen.mem_nhds hv₀
  filter_upwards [hball, hsrc] with v hvdist hvsrc
  have hq1 : qT2 (F v 0) = qT2 (v 0) := by
    have hmem : (t2Chart z₁).symm v ∈ (t2Chart z₂).source := hvsrc.2
    have h := (t2Chart z₂).left_inv hmem
    simpa only [F, OpenPartialHomeomorph.trans_apply, t2Chart_symm_apply] using h
  have hq0 : qT2 (F v₀ 0) = qT2 (v₀ 0) := by
    have hmem : (t2Chart z₁).symm v₀ ∈ (t2Chart z₂).source := hv₀.2
    have h := (t2Chart z₂).left_inv hmem
    simpa only [F, OpenPartialHomeomorph.trans_apply, t2Chart_symm_apply] using h
  have hmem1 : -(v 0) + F v 0 ∈ rhoLattice := QuotientAddGroup.eq.mp hq1.symm
  have hmem0 : -(v₀ 0) + F v₀ 0 ∈ rhoLattice := QuotientAddGroup.eq.mp hq0.symm
  have hdiff_mem : (F v 0 - v 0) - (F v₀ 0 - v₀ 0) ∈ rhoLattice := by
    have : (F v 0 - v 0) - (F v₀ 0 - v₀ 0) = (-(v 0) + F v 0) - (-(v₀ 0) + F v₀ 0) := by ring
    rw [this]
    exact rhoLattice.sub_mem hmem1 hmem0
  have hnorm : ‖(F v 0 - v 0) - (F v₀ 0 - v₀ 0)‖ < Real.pi := by
    have h0 : dist ((F v - v) 0) (c 0) ≤ dist (F v - v) c := dist_le_pi_dist _ _ 0
    rw [dist_eq_norm] at h0
    exact lt_of_le_of_lt h0 hvdist
  have hzero := rhoLattice_discrete hdiff_mem hnorm
  ext i
  fin_cases i
  change F v 0 = v 0 + (F v₀ 0 - v₀ 0)
  linear_combination hzero

private instance instComplexManifoldT2 :
    IsManifold 𝓘(ℂ, ComplexModel 1) (⊤ : WithTop ℕ∞) T2 := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rcases he with ⟨z₁, rfl⟩
  rcases he' with ⟨z₂, rfl⟩
  intro v₀ hv₀
  rcases t2Chart_transition_locally_add z₁ z₂ v₀ hv₀.1 with ⟨c, hfc⟩
  have hca : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => v + c) v₀ :=
    contDiffAt_id.add contDiffAt_const
  exact (hca.congr_of_eventuallyEq hfc).contDiffWithinAt

private instance instRealManifoldT2 :
    IsManifold 𝓘(ℝ, ComplexModel 1) (⊤ : WithTop ℕ∞) T2 := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rcases he with ⟨z₁, rfl⟩
  rcases he' with ⟨z₂, rfl⟩
  intro v₀ hv₀
  rcases t2Chart_transition_locally_add z₁ z₂ v₀ hv₀.1 with ⟨c, hfc⟩
  have hca : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => v + c) v₀ :=
    contDiffAt_id.add contDiffAt_const
  exact (hca.congr_of_eventuallyEq hfc).contDiffWithinAt

private lemma mfderiv_t2Chart_symm (z₀ : ℂ) (v : ComplexModel 1) (hv : v ∈ (t2Chart z₀).target) :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) (t2Chart z₀).symm v =
      ContinuousLinearMap.id ℝ (ComplexModel 1) := by
  have hsrc :
      v ∈ ((t2Chart z₀).symm.trans (chartAt (ComplexModel 1) ((t2Chart z₀).symm v))).source :=
    ⟨hv, mem_chart_source (ComplexModel 1) ((t2Chart z₀).symm v)⟩
  rcases t2Chart_transition_locally_add z₀ (t2Rep ((t2Chart z₀).symm v)) v hsrc with ⟨c, hfc⟩
  have hfd : HasFDerivAt (fun u : ComplexModel 1 => u + c)
      (ContinuousLinearMap.id ℝ (ComplexModel 1)) v :=
    (hasFDerivAt_id v).add_const c
  have hfd' : HasFDerivAt
      ((chartAt (ComplexModel 1) ((t2Chart z₀).symm v)) ∘ (t2Chart z₀).symm)
      (ContinuousLinearMap.id ℝ (ComplexModel 1)) v :=
    hfd.congr_of_eventuallyEq hfc
  have hmd : HasMFDerivAt 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) (t2Chart z₀).symm v
      (ContinuousLinearMap.id ℝ (ComplexModel 1)) :=
    hasMFDerivAt_of_chart ((t2Chart z₀).symm.continuousAt hv) hfd'
  exact hmd.mfderiv

/-! ### Section 5: Embedding `iotaT2 : S1 → T2`, involution `tauT2 : T2 → T2`, and two metrics -/

private noncomputable def iotaT2 : S1 → T2 :=
  QuotientAddGroup.lift twoPiZ
    ((QuotientAddGroup.mk' rhoLattice).comp Complex.ofRealHom.toAddMonoidHom)
    (by
      intro x hx
      rcases (mem_twoPiZ_iff x).mp hx with ⟨k, rfl⟩
      change qT2 (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨k, 0, ?_⟩
      push_cast
      ring)

private lemma iotaT2_qS1 (x : ℝ) : iotaT2 (qS1 x) = qT2 (x : ℂ) := rfl

private lemma iotaT2_injective : Function.Injective iotaT2 := by
  intro p₁ p₂ h
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective p₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective p₂
  change qT2 (x₁ : ℂ) = qT2 (x₂ : ℂ) at h
  have hmem : -(x₁ : ℂ) + (x₂ : ℂ) ∈ rhoLattice := QuotientAddGroup.eq.mp h
  rcases hmem with ⟨m, n, heq⟩
  have him : (-(x₁ : ℂ) + (x₂ : ℂ)).im = (n : ℝ) * Real.pi := by
    rw [heq]; simp
  have him0 : (-(x₁ : ℂ) + (x₂ : ℂ)).im = 0 := by simp
  have hn0 : n = 0 := by
    have : (n : ℝ) * Real.pi = 0 := by linarith
    have : (n : ℝ) = 0 := (mul_eq_zero.mp this).resolve_right (ne_of_gt Real.pi_pos)
    exact_mod_cast this
  subst hn0
  have hre : -x₁ + x₂ = (m : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Int.cast_zero, zero_mul, mul_zero,
      sub_zero, add_zero] at this
    push_cast at this
    linarith
  change QuotientAddGroup.mk x₁ = QuotientAddGroup.mk x₂
  rw [QuotientAddGroup.eq]
  exact (mem_twoPiZ_iff _).mpr ⟨m, hre⟩

private lemma iotaT2_continuous : Continuous iotaT2 :=
  continuous_quot_lift _ (continuous_quot_mk.comp Complex.continuous_ofReal)

private noncomputable def realToComplex1 : RealModel 1 →L[ℝ] ComplexModel 1 :=
  ContinuousLinearMap.pi fun _ : Fin 1 =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))

private lemma realToComplex1_apply (v : RealModel 1) :
    realToComplex1 v = fun _ => (v 0 : ℂ) := rfl

private lemma iotaT2_chart_eq (p : S1) :
    ∀ᶠ v in 𝓝 (chartAt (RealModel 1) p p),
      (chartAt (ComplexModel 1) (iotaT2 p) ∘ iotaT2 ∘ (chartAt (RealModel 1) p).symm) v =
        realToComplex1 v + (chartAt (ComplexModel 1) (iotaT2 p) (iotaT2 p) -
          realToComplex1 (chartAt (RealModel 1) p p)) := by
  let x₀ := s1Rep p
  let z₀ := t2Rep (iotaT2 p)
  have hdiff : qT2 (x₀ : ℂ) = qT2 z₀ := by
    rw [← iotaT2_qS1, qS1_s1Rep, qT2_t2Rep]
  let w : ℂ := z₀ - (x₀ : ℂ)
  have hw : w ∈ rhoLattice := by
    have : -(x₀ : ℂ) + z₀ ∈ rhoLattice := QuotientAddGroup.eq.mp hdiff
    simpa [w, sub_eq_add_neg, add_comm] using this
  have hvp : chartAt (RealModel 1) p p = fun _ => x₀ := by
    change s1Chart x₀ p = fun _ => x₀
    rw [← qS1_s1Rep p]
    exact s1Chart_apply_qS1 x₀ x₀ (by simp)
  have hzp : chartAt (ComplexModel 1) (iotaT2 p) (iotaT2 p) = fun _ => z₀ := by
    change t2Chart z₀ (iotaT2 p) = fun _ => z₀
    rw [← qT2_t2Rep (iotaT2 p)]
    exact t2Chart_apply_qT2 z₀ z₀ (by simp)
  have hball : ∀ᶠ v : RealModel 1 in 𝓝 (fun _ => x₀), dist (v 0) x₀ < 1 := by
    have hcont : Continuous (fun v : RealModel 1 => v 0) := continuous_apply 0
    exact (hcont.continuousAt (x := fun _ : Fin 1 => x₀)).eventually
      (Metric.ball_mem_nhds x₀ zero_lt_one)
  rw [hvp]
  filter_upwards [hball] with v hv
  have hq : iotaT2 ((chartAt (RealModel 1) p).symm v) = qT2 ((v 0 : ℂ) + w) := by
    change iotaT2 (qS1 (v 0)) = qT2 ((v 0 : ℂ) + w)
    rw [iotaT2_qS1]
    symm
    exact QuotientAddGroup.eq.mpr (by simpa [sub_eq_add_neg] using rhoLattice.neg_mem hw)
  have hdist : dist ((v 0 : ℂ) + w) z₀ < 1 := by
    have : (v 0 : ℂ) + w - z₀ = ((v 0 - x₀ : ℝ) : ℂ) := by
      simp only [w, Complex.ofReal_sub]; ring
    rw [dist_eq_norm, this, Complex.norm_real]
    simpa [Real.dist_eq] using hv
  change t2Chart z₀ (iotaT2 ((chartAt (RealModel 1) p).symm v)) = _
  rw [hq, t2Chart_apply_qT2 z₀ _ hdist, hzp]
  ext i
  fin_cases i
  simp [realToComplex1_apply, w]

private lemma iotaT2_analytic :
    ContMDiff 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) (⊤ : WithTop ℕ∞) iotaT2 := by
  intro p
  have hca : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun v : RealModel 1 => realToComplex1 v +
        (chartAt (ComplexModel 1) (iotaT2 p) (iotaT2 p) -
          realToComplex1 (chartAt (RealModel 1) p p)))
      (chartAt (RealModel 1) p p) :=
    realToComplex1.contDiff.contDiffAt.add contDiffAt_const
  exact contMDiffAt_of_chart iotaT2_continuous.continuousAt
    (hca.congr_of_eventuallyEq (iotaT2_chart_eq p))

private lemma mfderiv_iotaT2 (p : S1) :
    mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaT2 p = realToComplex1 := by
  have hfd : HasFDerivAt
      (chartAt (ComplexModel 1) (iotaT2 p) ∘ iotaT2 ∘ (chartAt (RealModel 1) p).symm)
      realToComplex1 (chartAt (RealModel 1) p p) :=
    (realToComplex1.hasFDerivAt.add_const _).congr_of_eventuallyEq (iotaT2_chart_eq p)
  exact (hasMFDerivAt_of_chart iotaT2_continuous.continuousAt hfd).mfderiv

private noncomputable def conjCLM1 : ComplexModel 1 →L[ℝ] ComplexModel 1 :=
  ContinuousLinearMap.pi fun _ : Fin 1 =>
    (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))

private lemma conjCLM1_apply (v : ComplexModel 1) :
    conjCLM1 v = fun _ => star (v 0) := rfl

private noncomputable def tauT2 : T2 → T2 :=
  QuotientAddGroup.lift rhoLattice
    ((QuotientAddGroup.mk' rhoLattice).comp Complex.conjLIE.toAddEquiv.toAddMonoidHom)
    (by
      intro z hz
      rcases hz with ⟨m, n, rfl⟩
      change qT2 (star (((((2 * m + n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) +
        (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨m + n, -n, ?_⟩
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring)

private lemma tauT2_qT2 (z : ℂ) : tauT2 (qT2 z) = qT2 (star z) := rfl

private lemma tauT2_continuous : Continuous tauT2 :=
  continuous_quot_lift _ (continuous_quot_mk.comp Complex.continuous_conj)

private lemma tauT2_invol (p : T2) : tauT2 (tauT2 p) = p := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
  simp [tauT2_qT2]

private lemma tauT2_chart_eq (p : T2) :
    ∀ᶠ v in 𝓝 (chartAt (ComplexModel 1) p p),
      (chartAt (ComplexModel 1) (tauT2 p) ∘ tauT2 ∘ (chartAt (ComplexModel 1) p).symm) v =
        conjCLM1 v + (chartAt (ComplexModel 1) (tauT2 p) (tauT2 p) -
          conjCLM1 (chartAt (ComplexModel 1) p p)) := by
  let z₀ := t2Rep p
  let z₁ := t2Rep (tauT2 p)
  have hdiff : qT2 (star z₀) = qT2 z₁ := by
    rw [← tauT2_qT2, qT2_t2Rep, qT2_t2Rep]
  let w : ℂ := z₁ - star z₀
  have hw : w ∈ rhoLattice := by
    have : -(star z₀) + z₁ ∈ rhoLattice := QuotientAddGroup.eq.mp hdiff
    simpa [w, sub_eq_add_neg, add_comm] using this
  have hvp : chartAt (ComplexModel 1) p p = fun _ => z₀ := by
    change t2Chart z₀ p = fun _ => z₀
    rw [← qT2_t2Rep p]
    exact t2Chart_apply_qT2 z₀ z₀ (by simp)
  have hzp : chartAt (ComplexModel 1) (tauT2 p) (tauT2 p) = fun _ => z₁ := by
    change t2Chart z₁ (tauT2 p) = fun _ => z₁
    rw [← qT2_t2Rep (tauT2 p)]
    exact t2Chart_apply_qT2 z₁ z₁ (by simp)
  have hball : ∀ᶠ v : ComplexModel 1 in 𝓝 (fun _ => z₀), dist (v 0) z₀ < 1 := by
    have hcont : Continuous (fun v : ComplexModel 1 => v 0) := continuous_apply 0
    exact (hcont.continuousAt (x := fun _ : Fin 1 => z₀)).eventually
      (Metric.ball_mem_nhds z₀ zero_lt_one)
  rw [hvp]
  filter_upwards [hball] with v hv
  have hq : tauT2 ((chartAt (ComplexModel 1) p).symm v) = qT2 (star (v 0) + w) := by
    change tauT2 (qT2 (v 0)) = qT2 (star (v 0) + w)
    rw [tauT2_qT2]
    symm
    exact QuotientAddGroup.eq.mpr (by simpa [sub_eq_add_neg] using rhoLattice.neg_mem hw)
  have hdist : dist (star (v 0) + w) z₁ < 1 := by
    have : star (v 0) + w - z₁ = star (v 0 - z₀) := by
      rw [star_sub]; dsimp only [w]; ring
    rw [dist_eq_norm, this, norm_star]
    simpa [dist_eq_norm] using hv
  change t2Chart z₁ (tauT2 ((chartAt (ComplexModel 1) p).symm v)) = _
  rw [hq, t2Chart_apply_qT2 z₁ _ hdist, hzp]
  ext i
  fin_cases i
  simp [conjCLM1_apply, w]

private lemma tauT2_analytic :
    ContMDiff 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) (⊤ : WithTop ℕ∞) tauT2 := by
  intro p
  have hca : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun v : ComplexModel 1 => conjCLM1 v +
        (chartAt (ComplexModel 1) (tauT2 p) (tauT2 p) -
          conjCLM1 (chartAt (ComplexModel 1) p p)))
      (chartAt (ComplexModel 1) p p) :=
    conjCLM1.contDiff.contDiffAt.add contDiffAt_const
  exact contMDiffAt_of_chart tauT2_continuous.continuousAt
    (hca.congr_of_eventuallyEq (tauT2_chart_eq p))

private lemma mfderiv_tauT2 (p : T2) :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) tauT2 p = conjCLM1 := by
  have hfd : HasFDerivAt
      (chartAt (ComplexModel 1) (tauT2 p) ∘ tauT2 ∘ (chartAt (ComplexModel 1) p).symm)
      conjCLM1 (chartAt (ComplexModel 1) p p) :=
    (conjCLM1.hasFDerivAt.add_const _).congr_of_eventuallyEq (tauT2_chart_eq p)
  exact (hasMFDerivAt_of_chart tauT2_continuous.continuousAt hfd).mfderiv

private lemma tauT2_fix : {p : T2 | tauT2 p = p} = Set.range iotaT2 := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hp
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
    change qT2 (star z) = qT2 z at hp
    have hmem : -(star z) + z ∈ rhoLattice := QuotientAddGroup.eq.mp hp
    rcases hmem with ⟨m, n, heq⟩
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, neg_add_cancel] at hre
    simp only [Complex.add_im, Complex.neg_im, Complex.star_def, Complex.conj_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add] at him
    have h2mn : 2 * m + n = 0 := by
      have : ((2 * m + n : ℤ) : ℝ) = 0 :=
        (mul_eq_zero.mp hre.symm).resolve_right (ne_of_gt Real.pi_pos)
      exact_mod_cast this
    have hn : n = -2 * m := by omega
    have hzim : z.im = -(m : ℝ) * Real.pi := by
      rw [hn] at him
      push_cast at him
      linarith
    refine ⟨qS1 (z.re + (m : ℝ) * Real.pi), ?_⟩
    rw [iotaT2_qS1]
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq]
    refine ⟨0, -m, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      push_cast
      ring
    · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, hzim]
      push_cast
      ring
  · rintro ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [iotaT2_qS1, tauT2_qT2]
    simp

/-- Metric factor `1 + sin^2(Im z)` well-defined on `T2`. -/
private noncomputable def sinSqFactor : T2 → ℝ :=
  Quotient.lift (fun z : ℂ => 1 + Real.sin z.im ^ 2) (by
    intro z₁ z₂ h
    have hmem : -z₁ + z₂ ∈ rhoLattice := QuotientAddGroup.eq.mp (Quotient.sound h)
    rcases hmem with ⟨m, n, heq⟩
    have him : z₂.im = z₁.im + (n : ℝ) * Real.pi := by
      have := congrArg Complex.im heq
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        at this
      linarith
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      norm_num
    rw [him, Real.sin_add_int_mul_pi, mul_pow, hsq, one_mul])

private lemma sinSqFactor_qT2 (z : ℂ) : sinSqFactor (qT2 z) = 1 + Real.sin z.im ^ 2 := rfl

/-- Flat Kahler embedding of `S1` into `T2`. -/
private noncomputable def E_flat : CompactKahlerEmbedding X1 where
  M := T2
  instTop := inferInstance
  instT2 := inferInstance
  instCompact := inferInstance
  instConnected := inferInstance
  instChart := instChartedT2
  instComplexMan := instComplexManifoldT2
  instRealMan := instRealManifoldT2
  G := fun _ => euclC
  G_symm := fun _ => euclC_symm
  G_pos := fun _ => euclC_pos
  G_hermitian := fun _ => euclC_hermitian
  G_analytic := fun e he => by
    rcases he with ⟨z₀, rfl⟩
    exact (contDiffOn_const (c := euclC)).congr fun z hz => by
      simp only [complexMetricChart, mfderiv_t2Chart_symm z₀ z hz]
      ext v w; rfl
  G_kahler := fun e _ z _ => alt3_complexModel1_eq_zero _
  iota := iotaT2
  iota_analytic := iotaT2_analytic
  iota_embedding := (iotaT2_continuous.isClosedEmbedding iotaT2_injective).isEmbedding
  iota_isometric := fun x v w => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective (x : S1)
    change euclC ((mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaT2 (qS1 r)) v)
      ((mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaT2 (qS1 r)) w) = euclR v w
    rw [mfderiv_iotaT2]
    change (v 0 : ℂ).re * (w 0 : ℂ).re + (v 0 : ℂ).im * (w 0 : ℂ).im = v 0 * w 0
    simp
  iota_totallyReal := fun x v w h => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective (x : S1)
    let L : RealModel 1 →L[ℝ] ComplexModel 1 :=
      mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaT2 (qS1 r)
    have hL : L = realToComplex1 := mfderiv_iotaT2 (qS1 r)
    have h' : L v = Complex.I • L w := h
    rw [hL] at h'
    have h0 := congrFun h' 0
    simp only [realToComplex1_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im] at hre him
    exact ⟨by ext i; fin_cases i; change v 0 = 0; linarith,
           by ext i; fin_cases i; change w 0 = 0; linarith⟩
  tau := tauT2
  tau_analytic := tauT2_analytic
  tau_invol := tauT2_invol
  tau_antiholomorphic := fun p v => by
    dsimp only []
    rw [mfderiv_tauT2]
    ext i
    fin_cases i
    simp [conjCLM1_apply]
  tau_isometric := fun p v w => by
    dsimp only []
    rw [mfderiv_tauT2]
    rw [show conjCLM1 v = fun i => star (v i) from by ext i; fin_cases i; rfl,
        show conjCLM1 w = fun i => star (w i) from by ext i; fin_cases i; rfl]
    exact euclC_conj v w
  tau_fix := tauT2_fix

/-- Curved real-analytic Kahler embedding of `S1` into `T2` with `G₂ = (1 + sin² y) (dx² + dy²)`. -/
private noncomputable def E_curved : CompactKahlerEmbedding X1 where
  M := T2
  instTop := inferInstance
  instT2 := inferInstance
  instCompact := inferInstance
  instConnected := inferInstance
  instChart := instChartedT2
  instComplexMan := instComplexManifoldT2
  instRealMan := instRealManifoldT2
  G := fun p => sinSqFactor p • euclC
  G_symm := fun p v w => by simp [euclC_symm]
  G_pos := fun p v hv => by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
    change (1 + Real.sin z.im ^ 2) * euclC v v > 0
    exact mul_pos (by positivity) (euclC_pos v hv)
  G_hermitian := fun p v w => by simp [euclC_hermitian]
  G_analytic := fun e he => by
    rcases he with ⟨z₀, rfl⟩
    have hfn : ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun z : ComplexModel 1 => (1 + Real.sin (z 0).im ^ 2) • euclC) := by
      have him : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : ComplexModel 1 => (z 0).im) :=
        Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 1))
      have hsc : ContDiff ℝ (⊤ : WithTop ℕ∞)
          (fun z : ComplexModel 1 => 1 + Real.sin (z 0).im ^ 2) :=
        contDiff_const.add ((Real.contDiff_sin.comp him).pow 2)
      exact contDiff_smul_euclC hsc
    refine hfn.contDiffOn.congr fun z hz => ?_
    simp only [complexMetricChart, mfderiv_t2Chart_symm z₀ z hz, t2Chart_symm_apply,
      sinSqFactor_qT2]
    ext v w; rfl
  G_kahler := fun e _ z _ => alt3_complexModel1_eq_zero _
  iota := iotaT2
  iota_analytic := iotaT2_analytic
  iota_embedding := (iotaT2_continuous.isClosedEmbedding iotaT2_injective).isEmbedding
  iota_isometric := fun x v w => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective (x : S1)
    change (sinSqFactor (iotaT2 (qS1 r)) • euclC)
      ((mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaT2 (qS1 r)) v)
      ((mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaT2 (qS1 r)) w) = euclR v w
    rw [mfderiv_iotaT2, iotaT2_qS1, sinSqFactor_qT2]
    simp only [Complex.ofReal_im, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_smul]
    change (v 0 : ℂ).re * (w 0 : ℂ).re + (v 0 : ℂ).im * (w 0 : ℂ).im = v 0 * w 0
    simp
  iota_totallyReal := E_flat.iota_totallyReal
  tau := tauT2
  tau_analytic := tauT2_analytic
  tau_invol := tauT2_invol
  tau_antiholomorphic := E_flat.tau_antiholomorphic
  tau_isometric := fun p v w => by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
    rw [mfderiv_tauT2, tauT2_qT2]
    change (1 + Real.sin (star z).im ^ 2) * euclC (conjCLM1 v) (conjCLM1 w) =
      (1 + Real.sin z.im ^ 2) * euclC v w
    simp only [Complex.star_def, Complex.conj_im, Real.sin_neg, neg_sq]
    rw [show conjCLM1 v = fun i => star (v i) from by ext i; fin_cases i; rfl,
        show conjCLM1 w = fun i => star (w i) from by ext i; fin_cases i; rfl, euclC_conj]
  tau_fix := tauT2_fix

/-! ### Section 6: Disproof of `GermUniqueness` (`¬ AreKahlerGermIso E_flat E_curved`) -/

private lemma not_germIso_flat_curved : ¬ AreKahlerGermIso E_flat E_curved := by
  rintro ⟨U₁, U₂, hU₁_open, hU₁_sub, hU₂_open, hU₂_sub, Φ, Ψ, hΦ_maps, _, _, _,
    hΦ_hol, _, hΦ_img, hΦ_iso⟩
  change Set T2 at U₁ U₂
  change IsOpen U₁ at hU₁_open
  change Set.range iotaT2 ⊆ U₁ at hU₁_sub
  change T2 → T2 at Φ
  change ContMDiffOn 𝓘(ℂ, ComplexModel 1) 𝓘(ℂ, ComplexModel 1) (⊤ : WithTop ℕ∞) Φ U₁ at hΦ_hol
  change Φ '' Set.range iotaT2 = Set.range iotaT2 at hΦ_img
  change ∀ p ∈ U₁, ∀ v w : ComplexModel 1,
    (sinSqFactor (Φ p) • euclC)
      (mfderivWithin 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) Φ U₁ p v)
      (mfderivWithin 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) Φ U₁ p w) =
      euclC v w at hΦ_iso
  -- Point `p₀ = qT2 0 ∈ range iotaT2 ⊆ U₁`, and `Φ p₀ ∈ range iotaT2`, so `Φ p₀ = qT2 (x₀ : ℂ)`.
  have hp₀_range : qT2 0 ∈ Set.range iotaT2 := ⟨qS1 0, by rw [iotaT2_qS1]; simp⟩
  have hp₀_U₁ : qT2 0 ∈ U₁ := hU₁_sub hp₀_range
  have hΦp₀_range : Φ (qT2 0) ∈ Set.range iotaT2 := by
    rw [← hΦ_img]; exact ⟨qT2 0, hp₀_range, rfl⟩
  rcases hΦp₀_range with ⟨s₀, hs₀⟩
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective s₀
  rw [iotaT2_qS1] at hs₀
  -- Choose `δ ∈ (0, 1/4)` so `qT2 '' B(0, δ) ⊆ U₁` and `Φ (qT2 '' B(0, δ)) ⊆ qT2 '' B(x₀, 1/4)`.
  have hΦ_contAt : ContinuousAt Φ (qT2 0) :=
    (hΦ_hol.continuousOn.continuousAt (hU₁_open.mem_nhds hp₀_U₁))
  have hV_open : IsOpen (qT2 '' Metric.ball (x₀ : ℂ) (1 / 4)) :=
    QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
  have hV_mem : Φ (qT2 0) ∈ qT2 '' Metric.ball (x₀ : ℂ) (1 / 4) := by
    rw [← hs₀]; exact ⟨(x₀ : ℂ), Metric.mem_ball_self (by norm_num), rfl⟩
  have hnhds : U₁ ∩ Φ ⁻¹' (qT2 '' Metric.ball (x₀ : ℂ) (1 / 4)) ∈ 𝓝 (qT2 0) :=
    Filter.inter_mem (hU₁_open.mem_nhds hp₀_U₁)
      (hΦ_contAt.preimage_mem_nhds (hV_open.mem_nhds hV_mem))
  have hnhds0 : qT2 ⁻¹' (U₁ ∩ Φ ⁻¹' (qT2 '' Metric.ball (x₀ : ℂ) (1 / 4))) ∈ 𝓝 (0 : ℂ) :=
    (continuous_quot_mk : Continuous qT2).continuousAt.preimage_mem_nhds hnhds
  rcases Metric.mem_nhds_iff.mp hnhds0 with ⟨δ₀, hδ₀_pos, hδ₀_sub⟩
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  -- Lift `Φ ∘ qT2` on `B(0, δ)` via the chart `t2Chart (x₀ : ℂ)`.
  let F : ℂ → ℂ := fun z => (t2Chart (x₀ : ℂ) (Φ (qT2 z))) 0
  have hF_spec : ∀ z ∈ Metric.ball (0 : ℂ) δ,
      qT2 (F z) = Φ (qT2 z) ∧ dist (F z) (x₀ : ℂ) < 1 / 4 := by
    intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) δ₀ := Metric.ball_subset_ball hδ_le_δ₀ hz
    have hmem := hδ₀_sub hz'
    rcases hmem.2 with ⟨w, hw, hqw⟩
    have hw1 : dist w (x₀ : ℂ) < 1 := lt_trans hw (by norm_num)
    have hFz : F z = w := by
      simp only [F, ← hqw, t2Chart_apply_qT2 (x₀ : ℂ) w hw1]
    rw [hFz]
    exact ⟨hqw, hw⟩
  -- `F` is holomorphic (`AnalyticOnNhd ℂ`) on `B(0, δ)`.
  have hF_hol : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) δ) := by
    intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) δ₀ := Metric.ball_subset_ball hδ_le_δ₀ hz
    have hqz_U₁ : qT2 z ∈ U₁ := (hδ₀_sub hz').1
    have hΦ_at : ContMDiffAt 𝓘(ℂ, ComplexModel 1) 𝓘(ℂ, ComplexModel 1) (⊤ : WithTop ℕ∞) Φ (qT2 z) :=
      hΦ_hol.contMDiffAt (hU₁_open.mem_nhds hqz_U₁)
    have hq_at : ContMDiffAt 𝓘(ℂ, ComplexModel 1) 𝓘(ℂ, ComplexModel 1) (⊤ : WithTop ℕ∞)
        (t2Chart (0 : ℂ)).symm (fun _ => z) := by
      have hz1 : (fun _ : Fin 1 => z) ∈ (t2Chart (0 : ℂ)).target :=
        t2Chart_mem_target (Metric.ball_subset_ball (by linarith) hz)
      have hmemA : t2Chart (0 : ℂ) ∈ atlas (ComplexModel 1) T2 := ⟨0, rfl⟩
      exact contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, ComplexModel 1))
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, ComplexModel 1)) hmemA) hz1
    have hc_at : ContMDiffAt 𝓘(ℂ, ComplexModel 1) 𝓘(ℂ, ComplexModel 1) (⊤ : WithTop ℕ∞)
        (t2Chart (x₀ : ℂ)) (Φ (qT2 z)) := by
      have hmemA : t2Chart (x₀ : ℂ) ∈ atlas (ComplexModel 1) T2 := ⟨(x₀ : ℂ), rfl⟩
      have hsrc : Φ (qT2 z) ∈ (t2Chart (x₀ : ℂ)).source := by
        rcases (hδ₀_sub hz').2 with ⟨w, hw, hqw⟩
        exact t2Chart_mem_source ⟨w, Metric.ball_subset_ball (by norm_num) hw, hqw⟩
      exact contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ, ComplexModel 1))
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, ComplexModel 1)) hmemA) hsrc
    have hcomp := (hc_at.comp (fun _ : Fin 1 => z) (hΦ_at.comp (fun _ : Fin 1 => z) hq_at))
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞)
        (fun w : ComplexModel 1 => t2Chart (x₀ : ℂ) (Φ (qT2 (w 0)))) (fun _ => z) :=
      (contMDiffAt_iff_contDiffAt.mp hcomp)
    have hconst_fn : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun w : ℂ => (fun _ : Fin 1 => w)) z :=
      contDiffAt_pi.mpr fun _ => contDiffAt_id
    have hproj : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => v 0)
        (t2Chart (x₀ : ℂ) (Φ (qT2 z))) :=
      (contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffAt
    have h1 : ContDiffAt ℂ (⊤ : WithTop ℕ∞)
        (fun w : ℂ => t2Chart (x₀ : ℂ) (Φ (qT2 w))) z :=
      ContDiffAt.comp (g := fun w : ComplexModel 1 => t2Chart (x₀ : ℂ) (Φ (qT2 (w 0))))
        (f := fun w : ℂ => fun _ : Fin 1 => w) z hcd hconst_fn
    have hFcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) F z :=
      ContDiffAt.comp (g := fun v : ComplexModel 1 => v 0)
        (f := fun w : ℂ => t2Chart (x₀ : ℂ) (Φ (qT2 w))) z hproj h1
    exact hFcd.analyticAt
  -- Compute the real `mfderivWithin` of `Φ` at `qT2 z` (`z ∈ B(0, δ)`) in terms of `deriv F z`.
  have hF_iso : ∀ z ∈ Metric.ball (0 : ℂ) δ,
      (1 + Real.sin (F z).im ^ 2) * Complex.normSq (deriv F z) = 1 := by
    intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) δ₀ := Metric.ball_subset_ball hδ_le_δ₀ hz
    have hqz_U₁ : qT2 z ∈ U₁ := (hδ₀_sub hz').1
    have hF_hd : HasDerivAt F (deriv F z) z :=
      (hF_hol z hz).differentiableAt.hasDerivAt
    -- Relate `mfderivWithin 𝓘(ℝ, _) 𝓘(ℝ, _) Φ U₁ (qT2 z)` to `fun v _ => deriv F z * v 0`.
    let L : ComplexModel 1 →L[ℝ] ComplexModel 1 :=
      ((deriv F z) • ContinuousLinearMap.id ℂ (ComplexModel 1)).restrictScalars ℝ
    have hL_apply : ∀ v : ComplexModel 1, L v = fun _ => deriv F z * v 0 := by
      intro v; ext i; fin_cases i; rfl
    have hmf_eq : mfderivWithin 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) Φ U₁ (qT2 z) = L := by
      rw [mfderivWithin_of_isOpen hU₁_open hqz_U₁]
      -- Compute `mfderiv Φ (qT2 z)` using `t2Chart 0` and `t2Chart x₀` transitions.
      have hsrc1 : qT2 z ∈ (t2Chart (0 : ℂ)).source :=
        t2Chart_mem_source ⟨z, Metric.ball_subset_ball (by linarith) hz, rfl⟩
      have hF_fderiv : HasFDerivAt (fun w : ComplexModel 1 => (fun _ : Fin 1 => F (w 0))) L
          (fun _ => z) := by
        refine hasFDerivAt_pi'' fun i => ?_
        fin_cases i
        change HasFDerivAt (fun w : ComplexModel 1 => F (w 0))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp L)
          (fun _ => z)
        have h1 := (hF_hd.hasFDerivAt).restrictScalars ℝ
        have h2 := h1.comp (fun _ : Fin 1 => z)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).hasFDerivAt
        have heqL :
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp L =
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)) := by
          ext v; simp [hL_apply, mul_comm]
        rw [heqL]
        exact h2
      -- Now transport across the translation charts `t2Chart 0` and `t2Chart x₀`!
      have htr_src : (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) ∈
          ((chartAt (ComplexModel 1) (qT2 z)).symm.trans (t2Chart (0 : ℂ))).source := by
        refine ⟨(chartAt (ComplexModel 1) (qT2 z)).map_source (mem_chart_source _ _), ?_⟩
        change (chartAt (ComplexModel 1) (qT2 z)).symm
          (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) ∈ (t2Chart (0 : ℂ)).source
        rw [(chartAt (ComplexModel 1) (qT2 z)).left_inv (mem_chart_source _ _)]
        exact hsrc1
      rcases t2Chart_transition_locally_add (t2Rep (qT2 z)) 0
        (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) htr_src with ⟨c₁, hc₁⟩
      change ∀ᶠ v in 𝓝 (chartAt (ComplexModel 1) (qT2 z) (qT2 z)),
        ((chartAt (ComplexModel 1) (qT2 z)).symm.trans (t2Chart (0 : ℂ))) v = v + c₁ at hc₁
      have htr_tgt : (fun _ : Fin 1 => F z) ∈
          ((t2Chart (x₀ : ℂ)).symm.trans (chartAt (ComplexModel 1) (Φ (qT2 z)))).source := by
        refine ⟨t2Chart_mem_target (lt_trans (hF_spec z hz).2 (by norm_num)), ?_⟩
        change (t2Chart (x₀ : ℂ)).symm (fun _ => F z) ∈
          (chartAt (ComplexModel 1) (Φ (qT2 z))).source
        rw [t2Chart_symm_apply, (hF_spec z hz).1]
        exact mem_chart_source (ComplexModel 1) (Φ (qT2 z))
      rcases t2Chart_transition_locally_add (x₀ : ℂ) (t2Rep (Φ (qT2 z)))
        (fun _ => F z) htr_tgt with ⟨c₂, hc₂⟩
      change ∀ᶠ v in 𝓝 (fun _ : Fin 1 => F z),
        ((t2Chart (x₀ : ℂ)).symm.trans (chartAt (ComplexModel 1) (Φ (qT2 z)))) v = v + c₂ at hc₂
      have hval1 : ((chartAt (ComplexModel 1) (qT2 z)).symm.trans (t2Chart (0 : ℂ)))
          (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) = fun _ => z := by
        simp only [OpenPartialHomeomorph.trans_apply,
          OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _)]
        exact t2Chart_apply_qT2 0 z (Metric.ball_subset_ball (by linarith) hz)
      have hval1' : chartAt (ComplexModel 1) (qT2 z) (qT2 z) + c₁ = fun _ => z := by
        rw [← hc₁.self_of_nhds, hval1]
      have hev : ∀ᶠ u in 𝓝 (chartAt (ComplexModel 1) (qT2 z) (qT2 z)),
          (chartAt (ComplexModel 1) (Φ (qT2 z)) ∘ Φ ∘ (chartAt (ComplexModel 1) (qT2 z)).symm) u =
            (fun _ : Fin 1 => F ((u + c₁) 0)) + c₂ := by
        have hopen1 : IsOpen
            ((chartAt (ComplexModel 1) (qT2 z)).symm.trans (t2Chart (0 : ℂ))).source :=
          ((chartAt (ComplexModel 1) (qT2 z)).symm.trans (t2Chart (0 : ℂ))).open_source
        have hcont1 : ContinuousAt (fun u => u + c₁) (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) :=
          continuousAt_id.add continuousAt_const
        have hball1 : ∀ᶠ u in 𝓝 (chartAt (ComplexModel 1) (qT2 z) (qT2 z)),
            (u + c₁) 0 ∈ Metric.ball (0 : ℂ) δ := by
          have : ContinuousAt (fun u : ComplexModel 1 => (u + c₁) 0)
              (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) :=
            (continuous_apply 0).continuousAt.comp hcont1
          exact this.eventually (by
            dsimp only []; rw [hval1']; exact Metric.isOpen_ball.mem_nhds hz)
        have hcont2 : ContinuousAt (fun u : ComplexModel 1 => (fun _ : Fin 1 => F ((u + c₁) 0)))
            (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) :=
          hF_fderiv.continuousAt.comp_of_eq hcont1 hval1'
        have hev2 : ∀ᶠ u in 𝓝 (chartAt (ComplexModel 1) (qT2 z) (qT2 z)),
            ((t2Chart (x₀ : ℂ)).symm.trans (chartAt (ComplexModel 1) (Φ (qT2 z))))
              (fun _ => F ((u + c₁) 0)) = (fun _ => F ((u + c₁) 0)) + c₂ := by
          have hval2 : (fun _ : Fin 1 => F ((chartAt (ComplexModel 1) (qT2 z) (qT2 z) + c₁) 0)) =
              fun _ => F z := by rw [hval1']
          exact hcont2.eventually (by dsimp only []; rw [hval2]; exact hc₂)
        filter_upwards [hc₁, hopen1.mem_nhds htr_src, hball1, hev2] with u hu1 hu_src hu_ball hu2
        have hsymm : (chartAt (ComplexModel 1) (qT2 z)).symm u = qT2 ((u + c₁) 0) := by
          have hsrc_u : (chartAt (ComplexModel 1) (qT2 z)).symm u ∈ (t2Chart (0 : ℂ)).source :=
            hu_src.2
          have hli := (t2Chart (0 : ℂ)).left_inv hsrc_u
          rw [← hu1]
          change (chartAt (ComplexModel 1) (qT2 z)).symm u =
            (t2Chart (0 : ℂ)).symm (t2Chart (0 : ℂ) ((chartAt (ComplexModel 1) (qT2 z)).symm u))
          exact hli.symm
        change chartAt (ComplexModel 1) (Φ (qT2 z))
          (Φ ((chartAt (ComplexModel 1) (qT2 z)).symm u)) = _
        rw [hsymm, ← (hF_spec _ hu_ball).1]
        simpa only [OpenPartialHomeomorph.trans_apply, t2Chart_symm_apply] using hu2
      have hfd_tot : HasFDerivAt
          (chartAt (ComplexModel 1) (Φ (qT2 z)) ∘ Φ ∘ (chartAt (ComplexModel 1) (qT2 z)).symm)
          L (chartAt (ComplexModel 1) (qT2 z) (qT2 z)) := by
        have hF_fderiv' : HasFDerivAt (fun w : ComplexModel 1 => (fun _ : Fin 1 => F (w 0))) L
            (chartAt (ComplexModel 1) (qT2 z) (qT2 z) + c₁) := by
          rw [hval1']; exact hF_fderiv
        have hcomp := (hF_fderiv'.comp (chartAt (ComplexModel 1) (qT2 z) (qT2 z))
          ((hasFDerivAt_id _).add_const c₁)).add_const c₂
        rw [ContinuousLinearMap.comp_id] at hcomp
        exact hcomp.congr_of_eventuallyEq hev
      exact (hasMFDerivAt_of_chart
        (hΦ_hol.continuousOn.continuousAt (hU₁_open.mem_nhds hqz_U₁)) hfd_tot).mfderiv
    -- Evaluate the isometry identity at `v = w = fun _ => 1`.
    have hiso := hΦ_iso (qT2 z) hqz_U₁ (fun _ => 1) (fun _ => 1)
    rw [hmf_eq] at hiso
    change sinSqFactor (Φ (qT2 z)) * euclC (L (fun _ => 1)) (L (fun _ => 1)) =
      euclC (fun _ => 1) (fun _ => 1) at hiso
    rw [← (hF_spec z hz).1, sinSqFactor_qT2] at hiso
    have hL1 : L (fun _ => 1) = fun _ => deriv F z := by
      rw [hL_apply]; ext i; fin_cases i; simp
    rw [hL1, euclC_apply, euclC_apply] at hiso
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] at hiso
    simpa [Complex.normSq_apply] using hiso
  -- For real `t ∈ (-δ, δ)`, `F t` is real (so `Im (F t) = 0`), hence `(deriv F t)^2 = 1`.
  have hF_real : ∀ t : ℝ, |t| < δ → (F (t : ℂ)).im = 0 := by
    intro t ht
    have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]; exact ht
    have hq_mem : Φ (qT2 (t : ℂ)) ∈ Set.range iotaT2 := by
      rw [← hΦ_img]
      exact ⟨qT2 (t : ℂ), ⟨qS1 t, iotaT2_qS1 t⟩, rfl⟩
    rcases hq_mem with ⟨s, hs⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [iotaT2_qS1] at hs
    have heq : qT2 (F (t : ℂ)) = qT2 (r : ℂ) := by rw [(hF_spec _ htb).1, ← hs]
    have hmem : -(F (t : ℂ)) + (r : ℂ) ∈ rhoLattice := QuotientAddGroup.eq.mp heq
    rcases hmem with ⟨m, n, hlat⟩
    have him : -(F (t : ℂ)).im = (n : ℝ) * Real.pi := by
      have := congrArg Complex.im hlat
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        at this
      exact this
    have him_small : |(F (t : ℂ)).im| < 1 / 4 := by
      have hdist := (hF_spec _ htb).2
      rw [dist_eq_norm] at hdist
      calc |(F (t : ℂ)).im| = |(F (t : ℂ) - (x₀ : ℂ)).im| := by simp
        _ ≤ ‖F (t : ℂ) - (x₀ : ℂ)‖ := Complex.abs_im_le_norm _
        _ < 1 / 4 := hdist
    have hn0 : n = 0 := by
      have : |(n : ℝ)| * Real.pi < 1 / 4 := by
        rw [← abs_of_pos Real.pi_pos, ← abs_mul, ← him, abs_neg]
        exact him_small
      have : |(n : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
      have hlt : |n| < 1 := by exact_mod_cast this
      have := abs_lt.mp hlt
      omega
    subst hn0
    simp at him
    exact him
  -- On `(-δ, δ)`, `deriv F (t : ℂ)` is real and has norm 1, so it equals `±1`,
  -- and is constant by connectedness.
  have hderiv_pm : ∀ t : ℝ, |t| < δ → deriv F (t : ℂ) = 1 ∨ deriv F (t : ℂ) = -1 := by
    intro t ht
    have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]; exact ht
    have hiso := hF_iso (t : ℂ) htb
    rw [hF_real t ht, Real.sin_zero] at hiso
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_mul] at hiso
    -- `deriv F (t : ℂ)` has imaginary part `0` since `t ↦ (F (t : ℂ)).im` is `0` near `t`.
    have him0 : (deriv F (t : ℂ)).im = 0 := by
      have hhdC : HasDerivAt F (deriv F (t : ℂ)) (t : ℂ) :=
        (hF_hol (t : ℂ) htb).differentiableAt.hasDerivAt
      have hhdR : HasDerivAt (fun s : ℝ => F (s : ℂ)) (deriv F (t : ℂ)) t :=
        hhdC.comp_ofReal
      have hhdIm : HasDerivAt (fun s : ℝ => (F (s : ℂ)).im) (deriv F (t : ℂ)).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hhdR
      have hev0 : (fun s : ℝ => (F (s : ℂ)).im) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have : Metric.ball t (δ - |t|) ∈ 𝓝 t :=
          Metric.ball_mem_nhds t (by linarith)
        filter_upwards [this] with s hs
        rw [Metric.mem_ball, Real.dist_eq] at hs
        exact hF_real s (by
          have : |s| ≤ |s - t| + |t| := by
            have h : s = (s - t) + t := by ring
            conv_lhs => rw [h]
            exact abs_add_le _ _
          linarith)
      have hhd0 : HasDerivAt (fun s : ℝ => (F (s : ℂ)).im) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0
      exact hhdIm.unique hhd0
    rw [Complex.normSq_apply, him0] at hiso
    have hre_sq : (deriv F (t : ℂ)).re ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hre_sq with h1 | h1
    · left; exact Complex.ext (by simp [h1]) (by simp [him0])
    · right; exact Complex.ext (by simp [h1]) (by simp [him0])
  -- By continuity of `t ↦ (deriv F (t : ℂ)).re` on `(-δ, δ)`,
  -- `deriv F (t : ℂ)` is constant `c ∈ {1, -1}`.
  let c : ℂ := deriv F 0
  have hc_pm : c = 1 ∨ c = -1 := hderiv_pm 0 (by simpa using hδ_pos)
  have hderiv_on_real : ∀ t : ℝ, |t| < δ → deriv F (t : ℂ) = c := by
    intro t ht
    by_contra hne
    have hcont : ContinuousOn (fun s : ℝ => (deriv F (s : ℂ)).re) (Set.Ioo (-δ) δ) := by
      have hhol_d : AnalyticOnNhd ℂ (deriv F) (Metric.ball (0 : ℂ) δ) := hF_hol.deriv
      have hcont_d : ContinuousOn (deriv F) (Metric.ball (0 : ℂ) δ) := hhol_d.continuousOn
      refine Complex.continuous_re.comp_continuousOn ?_
      refine hcont_d.comp Complex.continuous_ofReal.continuousOn fun s hs => ?_
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
      exact abs_lt.mpr hs
    have hconn : IsPreconnected (Set.Ioo (-δ) δ) := isPreconnected_Ioo
    have hval_t : (deriv F (t : ℂ)).re = -c.re := by
      rcases hc_pm with hc1 | hc1 <;> rcases hderiv_pm t ht with ht1 | ht1 <;>
        simp_all [c]
    have hc_re : c.re = 1 ∨ c.re = -1 := by rcases hc_pm with h | h <;> simp [h]
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have ht_mem : t ∈ Set.Ioo (-δ) δ := abs_lt.mp ht
    -- By IVT, `(deriv F (s : ℂ)).re` hits `0` at some `s ∈ (-δ, δ)`, impossible!
    have hzero_hit : (0 : ℝ) ∈ (fun s : ℝ => (deriv F (s : ℂ)).re) '' Set.Ioo (-δ) δ := by
      have hseg : (0 : ℝ) ∈ Set.Icc (min c.re (-c.re)) (max c.re (-c.re)) := by
        rcases hc_re with h | h <;> simp [h]
      have hsub := hconn.intermediate_value h0_mem ht_mem hcont
      rcases le_total c.re (-c.re) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hseg
        exact hsub (by
          change (0 : ℝ) ∈ Set.Icc c.re (deriv F (t : ℂ)).re
          rw [hval_t]; exact hseg)
      · have hsub' := hconn.intermediate_value ht_mem h0_mem hcont
        rw [min_eq_right hle, max_eq_left hle] at hseg
        exact hsub' (by
          change (0 : ℝ) ∈ Set.Icc (deriv F (t : ℂ)).re c.re
          rw [hval_t]; exact hseg)
    rcases hzero_hit with ⟨s, hs, hs0⟩
    rcases hderiv_pm s (abs_lt.mpr hs) with hs1 | hs1 <;> simp [hs1] at hs0
  -- Apply the holomorphic identity theorem to `deriv F` and constant `c` on `B(0, δ)`.
  have hderiv_eq_ball : ∀ z ∈ Metric.ball (0 : ℂ) δ, deriv F z = c := by
    have hhol_d : AnalyticOnNhd ℂ (deriv F) (Metric.ball (0 : ℂ) δ) := hF_hol.deriv
    have hhol_c : AnalyticOnNhd ℂ (fun _ : ℂ => c) (Metric.ball (0 : ℂ) δ) := analyticOnNhd_const
    have hconn : IsPreconnected (Metric.ball (0 : ℂ) δ) := (convex_ball (0 : ℂ) δ).isPreconnected
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ_pos
    have hmem_cl : (0 : ℂ) ∈ closure ({z | deriv F z = c} \ {0}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (δ / 2) (ε / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
      refine ⟨(t : ℂ), ⟨?_, ?_⟩, ?_⟩
      · exact hderiv_on_real t (by rw [abs_of_pos ht_pos]; linarith [min_le_left (δ / 2) (ε / 2)])
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)
      · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        linarith [min_le_right (δ / 2) (ε / 2)]
    exact hhol_d.eqOn_of_preconnected_of_mem_closure hhol_c hconn h0_mem hmem_cl
  -- Integrate `deriv F = c` along the line segment `0 → z` in `B(0, δ)` to get `F z = F 0 + c * z`.
  have hF_linear : ∀ z ∈ Metric.ball (0 : ℂ) δ, F z = F 0 + c * z := by
    intro z hz
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => F ((s : ℂ) * z) - (s : ℂ) * (c * z)) 0 t := by
      intro t ht
      have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
        rw [Metric.mem_ball, dist_zero_right] at hz
        nlinarith [ht.2, norm_nonneg z]
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
        rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at this
        exact this
      have h2 : HasDerivAt F c ((t : ℂ) * z) := by
        rw [← hderiv_eq_ball _ htz]
        exact (hF_hol _ htz).differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun s : ℝ => F ((s : ℂ) * z)) (c * z) t := by
        have := h2.scomp t h1
        rw [smul_eq_mul, mul_comm z c] at this
        exact this
      have h4 : HasDerivAt (fun s : ℝ => (s : ℂ) * (c * z)) (c * z) t := by
        have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (c * z)
        rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at this
        exact this
      have h5 := h3.sub h4
      rw [sub_self] at h5
      exact h5
    -- Use `Convex.is_const_of_fderivWithin_eq_zero` on `Set.Icc (0 : ℝ) 1`:
    have hEq := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (f := fun s : ℝ => F ((s : ℂ) * z) - (s : ℂ) * (c * z))
      (fun t ht => (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hd := (hdiff t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
        rw [hd.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        ext; simp)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, one_mul] at hEq
    linear_combination -hEq
  -- Evaluate at `z = (δ / 2 : ℝ) * I ∈ B(0, δ)`!
  let z_test : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hz_test : z_test ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hiso_test := hF_iso z_test hz_test
  rw [hderiv_eq_ball z_test hz_test] at hiso_test
  have hc_norm : Complex.normSq c = 1 := by
    rcases hc_pm with h | h <;> simp [h]
  rw [hc_norm, mul_one] at hiso_test
  have hF0_im : (F 0).im = 0 := hF_real 0 (by simpa using hδ_pos)
  have hFz_im : (F z_test).im = (c.re) * (δ / 2) := by
    rw [hF_linear z_test hz_test]
    rcases hc_pm with h | h <;> simp [h, z_test, hF0_im]
  have hsin_sq_pos : 0 < Real.sin (F z_test).im ^ 2 := by
    rw [hFz_im]
    have hsin_ne : Real.sin (c.re * (δ / 2)) ≠ 0 := by
      rcases hc_pm with h | h
      · rw [h, Complex.one_re, one_mul]
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three]))
      · rw [h, Complex.neg_re, Complex.one_re, neg_one_mul, Real.sin_neg]
        exact neg_ne_zero.mpr (ne_of_gt
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])))
    exact sq_pos_of_ne_zero hsin_ne
  linarith

/-! ### Section 7: Compact Riemann sphere `P1 = OnePoint ℂ` with Fubini-Study Kahler metric -/

private abbrev P1 : Type := OnePoint ℂ

private lemma onePoint_isOpen_range_coe : IsOpen (Set.range ((↑) : ℂ → P1)) := by
  have h : Set.range ((↑) : ℂ → P1) = {∞}ᶜ := by
    ext p
    cases p <;> simp
  rw [h]
  exact isClosed_singleton.isOpen_compl

private lemma onePoint_isOpen_inf_chart : IsOpen ({(∞ : P1)} ∪ ((↑) : ℂ → P1) '' {(0 : ℂ)}ᶜ) := by
  have hmem : (∞ : P1) ∈ ({(∞ : P1)} ∪ ((↑) : ℂ → P1) '' {(0 : ℂ)}ᶜ) :=
    Set.mem_union_left _ (Set.mem_singleton _)
  rw [OnePoint.isOpen_iff_of_mem hmem]
  have hpre : (((↑) : ℂ → P1) ⁻¹' ({∞} ∪ ((↑) : ℂ → P1) '' {(0 : ℂ)}ᶜ))ᶜ = {(0 : ℂ)} := by
    ext z; simp
  rw [hpre]
  exact ⟨isClosed_singleton, isCompact_singleton⟩

private noncomputable def p1Chart0 : OpenPartialHomeomorph P1 (ComplexModel 1) :=
  { toFun := fun p => fun _ => match p with | ∞ => 0 | OnePoint.some z => z
    invFun := fun v => OnePoint.some (v 0)
    source := Set.range ((↑) : ℂ → P1)
    target := Set.univ
    map_source' := fun _ _ => Set.mem_univ _
    map_target' := fun v _ => ⟨v 0, rfl⟩
    left_inv' := by rintro _ ⟨z, rfl⟩; rfl
    right_inv' := fun v _ => by ext i; fin_cases i; rfl
    open_source := onePoint_isOpen_range_coe
    open_target := isOpen_univ
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [continuous_iff_continuousAt]
      rintro ⟨p, z, rfl⟩
      have hemb : Topology.IsOpenEmbedding ((↑) : ℂ → P1) := OnePoint.isOpenEmbedding_coe
      rw [Metric.continuousAt_iff']
      intro ε hε
      have hV : IsOpen (((↑) : ℂ → P1) '' Metric.ball z ε) :=
        hemb.isOpenMap _ Metric.isOpen_ball
      have hmem : (z : P1) ∈ ((↑) : ℂ → P1) '' Metric.ball z ε :=
        ⟨z, Metric.mem_ball_self hε, rfl⟩
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → P1) '' Metric.ball z ε),
        (hV.preimage continuous_subtype_val).mem_nhds hmem, ?_⟩
      rintro ⟨q, hq⟩ ⟨w, hw, rfl⟩
      change dist (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) < ε
      rw [dist_pi_lt_iff hε]
      intro _; exact hw
    continuousOn_invFun :=
      (OnePoint.continuous_coe.comp (continuous_apply 0)).continuousOn }

private noncomputable def p1ChartInf : OpenPartialHomeomorph P1 (ComplexModel 1) :=
  { toFun := fun p => fun _ => match p with | ∞ => 0 | OnePoint.some z => z⁻¹
    invFun := fun v => if v 0 = 0 then ∞ else OnePoint.some (v 0)⁻¹
    source := {(∞ : P1)} ∪ ((↑) : ℂ → P1) '' {(0 : ℂ)}ᶜ
    target := Set.univ
    map_source' := fun _ _ => Set.mem_univ _
    map_target' := fun v _ => by
      by_cases h : v 0 = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact Set.mem_union_right _ ⟨(v 0)⁻¹, inv_ne_zero h, rfl⟩
    left_inv' := by
      rintro p (rfl | ⟨z, hz, rfl⟩)
      · simp
      · have hz' : z ≠ 0 := hz
        simp [inv_ne_zero hz']
    right_inv' := fun v _ => by
      by_cases h : v 0 = 0
      · ext i; fin_cases i; simp [h]
      · ext i; fin_cases i; simp [h]
    open_source := onePoint_isOpen_inf_chart
    open_target := isOpen_univ
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [continuous_iff_continuousAt]
      rintro ⟨p, hp⟩
      rw [Metric.continuousAt_iff']
      intro ε hε
      rcases hp with rfl | ⟨z, hz, rfl⟩
      · -- Continuity at `∞`: `|z⁻¹| < ε` iff `|z| > ε⁻¹`.
        let K : Set ℂ := Metric.closedBall 0 ε⁻¹
        have hK : IsCompact K := isCompact_closedBall 0 ε⁻¹
        let U : Set P1 := {∞} ∪ ((↑) : ℂ → P1) '' Kᶜ
        have hU_open : IsOpen U := by
          have hmemU : (∞ : P1) ∈ U := Set.mem_union_left _ (Set.mem_singleton _)
          rw [OnePoint.isOpen_iff_of_mem hmemU]
          have hpre : (((↑) : ℂ → P1) ⁻¹' U)ᶜ = K := by ext w; simp [U]
          rw [hpre]
          exact ⟨hK.isClosed, hK⟩
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Subtype.val ⁻¹' U,
          (hU_open.preimage continuous_subtype_val).mem_nhds
            (Set.mem_union_left _ (Set.mem_singleton _)), ?_⟩
        rintro ⟨q, hq⟩ hqU
        rcases hqU with rfl | ⟨w, hw, rfl⟩
        · simpa using hε
        · change dist (fun _ : Fin 1 => w⁻¹) (fun _ : Fin 1 => (0 : ℂ)) < ε
          rw [dist_pi_lt_iff hε]
          intro _
          rw [dist_zero_right, norm_inv]
          have hw' : ε⁻¹ < ‖w‖ := by
            have : ¬ ‖w‖ ≤ ε⁻¹ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hw
            linarith
          exact (inv_lt_iff_one_lt_mul₀ (lt_trans (inv_pos.mpr hε) hw')).mpr
            (by have := (inv_lt_iff_one_lt_mul₀ hε).mp hw'; linarith)
      · -- Continuity at `OnePoint.some z` with `z ≠ 0`.
        have hz' : z ≠ 0 := hz
        have hinv_cont : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_inv₀ hz'
        rcases Metric.continuousAt_iff.mp hinv_cont ε hε with ⟨δ, hδ, hδ_spec⟩
        let V : Set ℂ := Metric.ball z δ ∩ {(0 : ℂ)}ᶜ
        have hV_open : IsOpen (((↑) : ℂ → P1) '' V) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap _
            (Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl)
        have hmem : (z : P1) ∈ ((↑) : ℂ → P1) '' V :=
          ⟨z, ⟨Metric.mem_ball_self hδ, hz'⟩, rfl⟩
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → P1) '' V),
          (hV_open.preimage continuous_subtype_val).mem_nhds hmem, ?_⟩
        rintro ⟨q, hq⟩ ⟨w, ⟨hwB, _⟩, rfl⟩
        change dist (fun _ : Fin 1 => w⁻¹) (fun _ : Fin 1 => z⁻¹) < ε
        rw [dist_pi_lt_iff hε]
        intro _
        exact hδ_spec hwB
    continuousOn_invFun := by
      rw [continuousOn_univ, continuous_iff_continuousAt]
      intro v
      by_cases hv : v 0 = 0
      · -- Continuity of `invFun` at `v` with `v 0 = 0` (value `∞`).
        rw [ContinuousAt, if_pos hv]
        rw [tendsto_nhds]
        intro s hs hinf
        rw [OnePoint.isOpen_iff_of_mem hinf] at hs
        rcases hs.2.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
        let R' : ℝ := max R 1
        have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
        have hball : ∀ᶠ u : ComplexModel 1 in 𝓝 v, ‖u 0‖ < R'⁻¹ := by
          have hc : ContinuousAt (fun u : ComplexModel 1 => ‖u 0‖) v :=
            (continuous_norm.comp (continuous_apply 0)).continuousAt
          exact hc.eventually (by
            dsimp only []; rw [hv, norm_zero]; exact Iio_mem_nhds (inv_pos.mpr hR'_pos))
        filter_upwards [hball] with u hu
        change (if u 0 = 0 then (∞ : P1) else OnePoint.some (u 0)⁻¹) ∈ s
        by_cases hu0 : u 0 = 0
        · rw [if_pos hu0]; exact hinf
        · rw [if_neg hu0]
          have hnorm_inv : R < ‖(u 0)⁻¹‖ := by
            rw [norm_inv]
            have h1 : R' < ‖u 0‖⁻¹ :=
              (lt_inv_comm₀ hR'_pos (norm_pos_iff.mpr hu0)).mpr hu
            exact lt_of_le_of_lt (le_max_left R 1) h1
          have hnot : (u 0)⁻¹ ∉ ((↑) : ℂ → P1) ⁻¹' s → False := fun hmem => by
            have := hR hmem
            rw [Metric.mem_closedBall, dist_zero_right] at this
            linarith
          by_contra hn
          exact hnot hn
      · -- Continuity of `invFun` at `v` with `v 0 ≠ 0`.
        have hev : (fun u : ComplexModel 1 =>
            if u 0 = 0 then (∞ : P1) else OnePoint.some (u 0)⁻¹) =ᶠ[𝓝 v]
            fun u : ComplexModel 1 => OnePoint.some (u 0)⁻¹ := by
          have hc : ContinuousAt (fun u : ComplexModel 1 => u 0) v :=
            (continuous_apply 0).continuousAt
          filter_upwards [hc.eventually_ne hv] with u hu
          simp [hu]
        have h0 : ContinuousAt (fun u : ComplexModel 1 => u 0) v :=
          (continuous_apply 0).continuousAt
        have h1 : ContinuousAt (fun u : ComplexModel 1 => (u 0)⁻¹) v :=
          ContinuousAt.comp (f := fun u : ComplexModel 1 => u 0) (g := fun z : ℂ => z⁻¹)
            (continuousAt_inv₀ hv) h0
        have hc' : ContinuousAt (fun u : ComplexModel 1 => OnePoint.some (u 0)⁻¹) v :=
          OnePoint.continuous_coe.continuousAt.comp h1
        exact hc'.congr hev.symm }

private noncomputable instance instChartedP1 : ChartedSpace (ComplexModel 1) P1 where
  atlas := {p1Chart0, p1ChartInf}
  chartAt p := match p with | ∞ => p1ChartInf | OnePoint.some _ => p1Chart0
  mem_chart_source p := by
    induction p using OnePoint.rec with
    | infty => exact Set.mem_union_left _ (Set.mem_singleton _)
    | coe z => exact ⟨z, rfl⟩
  chart_mem_atlas p := by
    induction p using OnePoint.rec with
    | infty => exact Set.mem_insert_of_mem _ rfl
    | coe _ => exact Set.mem_insert _ _

private lemma p1_inv_transition_eq (v : ComplexModel 1) (hv : v 0 ≠ 0) :
    (p1Chart0.symm.trans p1ChartInf) v = (fun _ => (v 0)⁻¹) ∧
    (p1ChartInf.symm.trans p1Chart0) v = (fun _ => (v 0)⁻¹) := by
  constructor
  · rfl
  · change p1Chart0 (if v 0 = 0 then ∞ else OnePoint.some (v 0)⁻¹) = _
    simp only [hv, ↓reduceIte]
    rfl

private lemma p1_inv_contDiffOn_C :
    ContDiffOn ℂ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => (fun _ : Fin 1 => (v 0)⁻¹))
      {v : ComplexModel 1 | v 0 ≠ 0} := by
  intro v hv
  have h1 : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun w : ComplexModel 1 => (w 0)⁻¹) v :=
    (contDiffAt_inv ℂ hv).comp v (contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffAt
  exact (contDiffAt_pi.mpr fun _ => h1).contDiffWithinAt

private lemma p1_inv_contDiffOn_R :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => (fun _ : Fin 1 => (v 0)⁻¹))
      {v : ComplexModel 1 | v 0 ≠ 0} :=
  p1_inv_contDiffOn_C.restrict_scalars ℝ

private lemma p1Chart0_trans_p1ChartInf_source :
    (p1Chart0.symm.trans p1ChartInf).source = {v : ComplexModel 1 | v 0 ≠ 0} := by
  ext v
  simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_ofPred_eq]
  change (v ∈ Set.univ ∧ OnePoint.some (v 0) ∈ {(∞ : P1)} ∪ ((↑) : ℂ → P1) '' {(0 : ℂ)}ᶜ) ↔
    v 0 ≠ 0
  simp only [Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_compl_iff]
  constructor
  · rintro (h | ⟨w, hw, hEq⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact (OnePoint.coe_injective hEq) ▸ hw
  · intro hv
    exact Or.inr ⟨v 0, hv, rfl⟩

private lemma p1ChartInf_trans_p1Chart0_source :
    (p1ChartInf.symm.trans p1Chart0).source = {v : ComplexModel 1 | v 0 ≠ 0} := by
  ext v
  simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_ofPred_eq]
  change (v ∈ Set.univ ∧
      (if v 0 = 0 then ∞ else OnePoint.some (v 0)⁻¹) ∈ Set.range ((↑) : ℂ → P1)) ↔
    v 0 ≠ 0
  simp only [Set.mem_univ, true_and, Set.mem_range]
  by_cases hv : v 0 = 0
  · simp [hv, OnePoint.coe_ne_infty]
  · simp only [hv, ↓reduceIte]
    exact ⟨fun _ => hv, fun _ => ⟨(v 0)⁻¹, rfl⟩⟩

private instance instComplexManifoldP1 :
    IsManifold 𝓘(ℂ, ComplexModel 1) (⊤ : WithTop ℕ∞) P1 := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
    Set.range_id, Set.inter_univ, Function.comp_id, Function.id_comp]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id.congr fun v hv => p1Chart0.right_inv hv.1
  · rw [p1Chart0_trans_p1ChartInf_source]
    exact p1_inv_contDiffOn_C.congr fun v hv => (p1_inv_transition_eq v hv).1
  · rw [p1ChartInf_trans_p1Chart0_source]
    exact p1_inv_contDiffOn_C.congr fun v hv => (p1_inv_transition_eq v hv).2
  · exact contDiffOn_id.congr fun v hv => p1ChartInf.right_inv hv.1

private instance instRealManifoldP1 :
    IsManifold 𝓘(ℝ, ComplexModel 1) (⊤ : WithTop ℕ∞) P1 := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
    Set.range_id, Set.inter_univ, Function.comp_id, Function.id_comp]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id.congr fun v hv => p1Chart0.right_inv hv.1
  · rw [p1Chart0_trans_p1ChartInf_source]
    exact p1_inv_contDiffOn_R.congr fun v hv => (p1_inv_transition_eq v hv).1
  · rw [p1ChartInf_trans_p1Chart0_source]
    exact p1_inv_contDiffOn_R.congr fun v hv => (p1_inv_transition_eq v hv).2
  · exact contDiffOn_id.congr fun v hv => p1ChartInf.right_inv hv.1

/-- Fubini-Study conformal factor `4 / (1 + |z|^2)^2` on `ℂ`. -/
private noncomputable def fsFactor (z : ℂ) : ℝ :=
  4 / (1 + Complex.normSq z) ^ 2

private lemma fsFactor_pos (z : ℂ) : 0 < fsFactor z := by
  unfold fsFactor
  have h : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  positivity

private lemma fsFactor_contDiff :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => fsFactor (v 0) • euclC) := by
  have hre : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => (v 0).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 1))
  have him : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => (v 0).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 1))
  have hnsq : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => 1 + Complex.normSq (v 0)) := by
    have : (fun v : ComplexModel 1 => 1 + Complex.normSq (v 0)) =
        fun v => 1 + ((v 0).re ^ 2 + (v 0).im ^ 2) := by
      ext v; simp [Complex.normSq_apply, sq]
    rw [this]
    exact contDiff_const.add ((hre.pow 2).add (him.pow 2))
  have hfs : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => fsFactor (v 0)) := by
    refine contDiff_const.div (hnsq.pow 2) fun v => ?_
    have h : 0 < 1 + Complex.normSq (v 0) := by linarith [Complex.normSq_nonneg (v 0)]
    positivity
  exact contDiff_smul_euclC hfs

private noncomputable def G_FS (p : P1) : ComplexModel 1 →L[ℝ] ComplexModel 1 →L[ℝ] ℝ :=
  match p with
  | ∞ => (4 : ℝ) • euclC
  | OnePoint.some z => fsFactor z • euclC

private lemma mfderiv_p1Chart0_symm (v : ComplexModel 1) :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) p1Chart0.symm v =
      ContinuousLinearMap.id ℝ (ComplexModel 1) := by
  have heq : (chartAt (ComplexModel 1) (p1Chart0.symm v) ∘ p1Chart0.symm) = id := by
    ext u i; fin_cases i; rfl
  have hfd : HasFDerivAt (chartAt (ComplexModel 1) (p1Chart0.symm v) ∘ p1Chart0.symm)
      (ContinuousLinearMap.id ℝ (ComplexModel 1)) v := by
    rw [heq]; exact hasFDerivAt_id v
  exact (hasMFDerivAt_of_chart (p1Chart0.symm.continuousAt (Set.mem_univ v)) hfd).mfderiv

private lemma mfderiv_p1ChartInf_symm_zero :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) p1ChartInf.symm 0 =
      ContinuousLinearMap.id ℝ (ComplexModel 1) := by
  have hch : chartAt (ComplexModel 1) (p1ChartInf.symm 0) = p1ChartInf := by
    change chartAt (ComplexModel 1) (if (0 : ComplexModel 1) 0 = 0 then ∞ else _) = p1ChartInf
    simp only [Pi.zero_apply, ↓reduceIte]
    rfl
  have heq : (chartAt (ComplexModel 1) (p1ChartInf.symm 0) ∘ p1ChartInf.symm) = id := by
    rw [hch]
    ext u i
    fin_cases i
    change (p1ChartInf (p1ChartInf.symm u)) 0 = u 0
    rw [p1ChartInf.right_inv (Set.mem_univ u)]
  have hfd : HasFDerivAt (chartAt (ComplexModel 1) (p1ChartInf.symm 0) ∘ p1ChartInf.symm)
      (ContinuousLinearMap.id ℝ (ComplexModel 1)) 0 := by
    rw [heq]; exact hasFDerivAt_id (0 : ComplexModel 1)
  exact (hasMFDerivAt_of_chart (p1ChartInf.symm.continuousAt (Set.mem_univ 0)) hfd).mfderiv

private lemma mfderiv_p1ChartInf_symm_ne_zero (v : ComplexModel 1) (hv : v 0 ≠ 0) :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) p1ChartInf.symm v =
      (-(v 0 ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexModel 1)).restrictScalars ℝ := by
  let L : ComplexModel 1 →L[ℝ] ComplexModel 1 :=
    (-(v 0 ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexModel 1)).restrictScalars ℝ
  have hev : (chartAt (ComplexModel 1) (p1ChartInf.symm v) ∘ p1ChartInf.symm) =ᶠ[𝓝 v]
      fun u : ComplexModel 1 => (fun _ : Fin 1 => (u 0)⁻¹) := by
    have hc : ContinuousAt (fun u : ComplexModel 1 => u 0) v := (continuous_apply 0).continuousAt
    filter_upwards [hc.eventually_ne hv] with u hu
    have hchart : chartAt (ComplexModel 1) (p1ChartInf.symm v) = p1Chart0 := by
      change chartAt (ComplexModel 1) (if v 0 = 0 then ∞ else OnePoint.some (v 0)⁻¹) = p1Chart0
      rw [if_neg hv]
      rfl
    rw [Function.comp_apply, hchart]
    exact (p1_inv_transition_eq u hu).2
  have hd : HasDerivAt (fun z : ℂ => z⁻¹) (-(v 0 ^ 2)⁻¹) (v 0) := hasDerivAt_inv hv
  have hfd : HasFDerivAt (fun u : ComplexModel 1 => (fun _ : Fin 1 => (u 0)⁻¹)) L v := by
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    change HasFDerivAt (fun u : ComplexModel 1 => (u 0)⁻¹)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp L) v
    have h1 := (hd.hasFDerivAt.restrictScalars ℝ).comp v
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).hasFDerivAt
    have heqL : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp L =
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(v 0 ^ 2)⁻¹)).restrictScalars ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)) := by
      ext u; simp [L, mul_comm]
    rw [heqL]
    exact h1
  exact (hasMFDerivAt_of_chart (p1ChartInf.symm.continuousAt (Set.mem_univ v))
    (hfd.congr_of_eventuallyEq hev)).mfderiv

private noncomputable def iotaP1 : S1 → P1 :=
  Quotient.lift (fun x : ℝ => (Complex.exp ((x : ℂ) * Complex.I) : P1)) (by
    intro x₁ x₂ h
    have hmem : -x₁ + x₂ ∈ twoPiZ := QuotientAddGroup.eq.mp (Quotient.sound h)
    rcases (mem_twoPiZ_iff _).mp hmem with ⟨k, hk⟩
    have hx₂ : x₂ = x₁ + (k : ℝ) * (2 * Real.pi) := by linarith
    rw [hx₂]
    congr 1
    have : ((x₁ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (x₁ : ℂ) * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

private lemma iotaP1_qS1 (x : ℝ) : iotaP1 (qS1 x) = (Complex.exp ((x : ℂ) * Complex.I) : P1) := rfl

private lemma iotaP1_continuous : Continuous iotaP1 :=
  continuous_quot_lift _ (OnePoint.continuous_coe.comp
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))

private lemma iotaP1_injective : Function.Injective iotaP1 := by
  intro p₁ p₂ h
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective p₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective p₂
  have he : Complex.exp ((x₁ : ℂ) * Complex.I) = Complex.exp ((x₂ : ℂ) * Complex.I) :=
    OnePoint.coe_injective h
  have h1 : Complex.exp ((-(x₁ : ℂ) + (x₂ : ℂ)) * Complex.I) = 1 := by
    have : (-(x₁ : ℂ) + (x₂ : ℂ)) * Complex.I = (x₂ : ℂ) * Complex.I - (x₁ : ℂ) * Complex.I := by
      ring
    rw [this, Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
  have hre : -x₁ + x₂ = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at this
    linarith
  change QuotientAddGroup.mk x₁ = QuotientAddGroup.mk x₂
  rw [QuotientAddGroup.eq]
  exact (mem_twoPiZ_iff _).mpr ⟨k, hre⟩

private noncomputable def expDerivCLM (x : ℝ) : RealModel 1 →L[ℝ] ComplexModel 1 :=
  ((Complex.I * Complex.exp ((x : ℂ) * Complex.I)) •
    ContinuousLinearMap.id ℂ (ComplexModel 1)).restrictScalars ℝ |>.comp realToComplex1

private lemma expDerivCLM_apply (x : ℝ) (v : RealModel 1) :
    expDerivCLM x v = fun _ => (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) * (v 0 : ℂ) := by
  ext i; fin_cases i
  simp [expDerivCLM, realToComplex1_apply]

private lemma iotaP1_analytic :
    ContMDiff 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) (⊤ : WithTop ℕ∞) iotaP1 := by
  intro p
  have heq : (chartAt (ComplexModel 1) (iotaP1 p) ∘ iotaP1 ∘ (chartAt (RealModel 1) p).symm) =
      fun v : RealModel 1 => (fun _ : Fin 1 => Complex.exp ((v 0 : ℂ) * Complex.I)) := by
    ext v i
    fin_cases i
    have hchart : chartAt (ComplexModel 1) (iotaP1 p) = p1Chart0 := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
      rfl
    rw [Function.comp_apply, Function.comp_apply, hchart]
    rfl
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun v : RealModel 1 => Complex.exp ((v 0 : ℂ) * Complex.I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).mul contDiff_const)
  have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (chartAt (ComplexModel 1) (iotaP1 p) ∘ iotaP1 ∘ (chartAt (RealModel 1) p).symm)
      (chartAt (RealModel 1) p p) := by
    rw [heq]
    exact (contDiff_pi.mpr fun _ => h1).contDiffAt
  exact contMDiffAt_of_chart iotaP1_continuous.continuousAt hcd

private lemma mfderiv_iotaP1 (p : S1) :
    mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaP1 p = expDerivCLM (s1Rep p) := by
  let x := s1Rep p
  have hvp : chartAt (RealModel 1) p p = fun _ => x := by
    change s1Chart x p = fun _ => x
    rw [← qS1_s1Rep p]
    exact s1Chart_apply_qS1 x x (by simp)
  have heq : (chartAt (ComplexModel 1) (iotaP1 p) ∘ iotaP1 ∘ (chartAt (RealModel 1) p).symm) =
      fun v : RealModel 1 => (fun _ : Fin 1 => Complex.exp ((v 0 : ℂ) * Complex.I)) := by
    ext v i; fin_cases i
    have hchart : chartAt (ComplexModel 1) (iotaP1 p) = p1Chart0 := by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective p; rfl
    rw [Function.comp_apply, Function.comp_apply, hchart]; rfl
  have hd : HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) x := by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
    have h2 : HasDerivAt (Complex.exp ∘ fun r : ℝ => (r : ℂ) * Complex.I)
        (Complex.I • Complex.exp ((x : ℂ) * Complex.I)) x :=
      (Complex.hasDerivAt_exp ((x : ℂ) * Complex.I)).scomp x h1
    exact h2
  have hfd : HasFDerivAt
      (fun v : RealModel 1 => (fun _ : Fin 1 => Complex.exp ((v 0 : ℂ) * Complex.I)))
      (expDerivCLM x) (fun _ => x) := by
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    change HasFDerivAt (fun v : RealModel 1 => Complex.exp ((v 0 : ℂ) * Complex.I))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp
        (expDerivCLM x)) (fun _ => x)
    have h1 := hd.hasFDerivAt.comp (fun _ : Fin 1 => x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt
    have heqL : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp
        (expDerivCLM x) =
        (ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * Complex.exp ((x : ℂ) * Complex.I))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        expDerivCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]
      ring
    rw [heqL]
    exact h1
  have hfd' : HasFDerivAt
      (chartAt (ComplexModel 1) (iotaP1 p) ∘ iotaP1 ∘ (chartAt (RealModel 1) p).symm)
      (expDerivCLM x) (chartAt (RealModel 1) p p) := by
    rw [heq, hvp]
    exact hfd
  exact (hasMFDerivAt_of_chart iotaP1_continuous.continuousAt hfd').mfderiv

private noncomputable def tauP1 : P1 → P1
  | ∞ => OnePoint.some 0
  | OnePoint.some z => if z = 0 then ∞ else OnePoint.some (star z)⁻¹

private lemma tauP1_invol (p : P1) : tauP1 (tauP1 p) = p := by
  induction p using OnePoint.rec with
  | infty => simp [tauP1]
  | coe z =>
    by_cases hz : z = 0
    · simp [tauP1, hz]
    · simp [tauP1, hz]

private lemma tauP1_chart_inf_to_0 :
    ∀ v : ComplexModel 1, p1Chart0 (tauP1 (p1ChartInf.symm v)) = conjCLM1 v := by
  intro v
  change p1Chart0 (tauP1 (if v 0 = 0 then ∞ else OnePoint.some (v 0)⁻¹)) = conjCLM1 v
  by_cases hv : v 0 = 0
  · ext i; fin_cases i
    simp [hv, tauP1, p1Chart0, conjCLM1_apply]
  · ext i; fin_cases i
    simp [hv, tauP1, p1Chart0, conjCLM1_apply]

private lemma tauP1_chart_0_to_inf :
    ∀ v : ComplexModel 1, p1ChartInf (tauP1 (p1Chart0.symm v)) = conjCLM1 v := by
  intro v
  change p1ChartInf (tauP1 (OnePoint.some (v 0))) = conjCLM1 v
  by_cases hv : v 0 = 0
  · ext i; fin_cases i
    simp [hv, tauP1, p1ChartInf, conjCLM1_apply]
  · ext i; fin_cases i
    simp [hv, tauP1, p1ChartInf, conjCLM1_apply]

private lemma tauP1_continuous : Continuous tauP1 := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | infty =>
    have hcomp : ContinuousAt (p1Chart0.symm ∘ conjCLM1 ∘ p1ChartInf) ∞ :=
      (p1Chart0.symm.continuousAt (Set.mem_univ _)).comp
        (conjCLM1.continuous.continuousAt.comp
          (p1ChartInf.continuousAt (Set.mem_union_left _ (Set.mem_singleton _))))
    refine hcomp.congr ?_
    filter_upwards [p1ChartInf.open_source.mem_nhds
      (Set.mem_union_left _ (Set.mem_singleton _))] with q hq
    have h1 := tauP1_chart_inf_to_0 (p1ChartInf q)
    rw [p1ChartInf.left_inv hq] at h1
    rw [Function.comp_apply, Function.comp_apply, ← h1]
    have hmem : tauP1 q ∈ p1Chart0.source := by
      rcases hq with rfl | ⟨w, hw, rfl⟩
      · exact ⟨0, rfl⟩
      · simp only [tauP1, show w ≠ 0 from hw, ↓reduceIte, p1Chart0]
        exact ⟨(star w)⁻¹, rfl⟩
    exact p1Chart0.left_inv hmem
  | coe z =>
    have hcomp : ContinuousAt (p1ChartInf.symm ∘ conjCLM1 ∘ p1Chart0) (OnePoint.some z) :=
      (p1ChartInf.symm.continuousAt (Set.mem_univ _)).comp
        (conjCLM1.continuous.continuousAt.comp
          (p1Chart0.continuousAt ⟨z, rfl⟩))
    refine hcomp.congr ?_
    filter_upwards [p1Chart0.open_source.mem_nhds ⟨z, rfl⟩] with q hq
    have h1 := tauP1_chart_0_to_inf (p1Chart0 q)
    rw [p1Chart0.left_inv hq] at h1
    rw [Function.comp_apply, Function.comp_apply, ← h1]
    have hmem : tauP1 q ∈ p1ChartInf.source := by
      rcases hq with ⟨w, rfl⟩
      by_cases hw : w = 0
      · simp [tauP1, hw, p1ChartInf]
      · simp only [tauP1, hw, ↓reduceIte, p1ChartInf]
        exact Set.mem_union_right _ ⟨(star w)⁻¹, inv_ne_zero (star_ne_zero.mpr hw), rfl⟩
    exact p1ChartInf.left_inv hmem

private lemma tauP1_analytic :
    ContMDiff 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) (⊤ : WithTop ℕ∞) tauP1 := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    have heq : (chartAt (ComplexModel 1) (tauP1 ∞) ∘ tauP1 ∘ (chartAt (ComplexModel 1) ∞).symm) =
        conjCLM1 := funext tauP1_chart_inf_to_0
    exact contMDiffAt_of_chart tauP1_continuous.continuousAt
      (by rw [heq]; exact conjCLM1.contDiff.contDiffAt)
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      have htau0 : tauP1 (OnePoint.some 0) = ∞ := by simp [tauP1]
      have heq : (chartAt (ComplexModel 1) (tauP1 (OnePoint.some 0)) ∘ tauP1 ∘
          (chartAt (ComplexModel 1) (OnePoint.some 0)).symm) = conjCLM1 := by
        rw [htau0]
        change p1ChartInf ∘ tauP1 ∘ p1Chart0.symm = conjCLM1
        exact funext tauP1_chart_0_to_inf
      exact contMDiffAt_of_chart tauP1_continuous.continuousAt
        (by rw [heq]; exact conjCLM1.contDiff.contDiffAt)
    · have hev : (chartAt (ComplexModel 1) (tauP1 (OnePoint.some z)) ∘ tauP1 ∘
          (chartAt (ComplexModel 1) (OnePoint.some z)).symm) =ᶠ[𝓝 (fun _ => z)]
          fun v : ComplexModel 1 => (fun _ : Fin 1 => (star (v 0))⁻¹) := by
        have hc : ContinuousAt (fun v : ComplexModel 1 => v 0) (fun _ => z) :=
          (continuous_apply 0).continuousAt
        filter_upwards [hc.eventually_ne hz] with v hv
        have hchart : chartAt (ComplexModel 1) (tauP1 (OnePoint.some z)) = p1Chart0 := by
          change chartAt (ComplexModel 1) (if z = 0 then ∞ else OnePoint.some (star z)⁻¹) = p1Chart0
          rw [if_neg hz]; rfl
        rw [Function.comp_apply, Function.comp_apply, hchart]
        change p1Chart0 (tauP1 (OnePoint.some (v 0))) = _
        simp only [tauP1, hv, ↓reduceIte]; rfl
      have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (fun v : ComplexModel 1 => (fun _ : Fin 1 => (star (v 0))⁻¹)) (fun _ => z) := by
        have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun w : ℂ => w⁻¹) (star z) :=
          (contDiffAt_inv ℂ (star_ne_zero.mpr hz)).restrict_scalars ℝ
        have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun v : ComplexModel 1 => (star (v 0))⁻¹)
            (fun _ => z) :=
          h1.comp (fun _ => z)
            ((Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
              (contDiff_apply ℝ ℂ (0 : Fin 1))).contDiffAt)
        exact contDiffAt_pi.mpr fun _ => h2
      have hval : chartAt (ComplexModel 1) (OnePoint.some z) (OnePoint.some z) = fun _ => z := rfl
      exact contMDiffAt_of_chart tauP1_continuous.continuousAt
        (by rw [hval]; exact hcd.congr_of_eventuallyEq hev)

private lemma mfderiv_tauP1_infty :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) tauP1 ∞ = conjCLM1 := by
  have heq : (chartAt (ComplexModel 1) (tauP1 ∞) ∘ tauP1 ∘ (chartAt (ComplexModel 1) ∞).symm) =
      conjCLM1 := funext tauP1_chart_inf_to_0
  exact (hasMFDerivAt_of_chart tauP1_continuous.continuousAt
    (by rw [heq]; exact conjCLM1.hasFDerivAt)).mfderiv

private lemma mfderiv_tauP1_zero :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) tauP1 (OnePoint.some 0) = conjCLM1 := by
  have htau0 : tauP1 (OnePoint.some 0) = ∞ := by simp [tauP1]
  have heq : (chartAt (ComplexModel 1) (tauP1 (OnePoint.some 0)) ∘ tauP1 ∘
      (chartAt (ComplexModel 1) (OnePoint.some 0)).symm) = conjCLM1 := by
    rw [htau0]
    change p1ChartInf ∘ tauP1 ∘ p1Chart0.symm = conjCLM1
    exact funext tauP1_chart_0_to_inf
  exact (hasMFDerivAt_of_chart tauP1_continuous.continuousAt
    (by rw [heq]; exact conjCLM1.hasFDerivAt)).mfderiv

private lemma mfderiv_tauP1_ne_zero (z : ℂ) (hz : z ≠ 0) :
    mfderiv 𝓘(ℝ, ComplexModel 1) 𝓘(ℝ, ComplexModel 1) tauP1 (OnePoint.some z) =
      ((-(star z ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexModel 1)).restrictScalars ℝ).comp
        conjCLM1 := by
  let L : ComplexModel 1 →L[ℝ] ComplexModel 1 :=
    ((-(star z ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexModel 1)).restrictScalars ℝ).comp
      conjCLM1
  have hev : (chartAt (ComplexModel 1) (tauP1 (OnePoint.some z)) ∘ tauP1 ∘
      (chartAt (ComplexModel 1) (OnePoint.some z)).symm) =ᶠ[𝓝 (fun _ => z)]
      fun v : ComplexModel 1 => (fun _ : Fin 1 => (star (v 0))⁻¹) := by
    have hc : ContinuousAt (fun v : ComplexModel 1 => v 0) (fun _ => z) :=
      (continuous_apply 0).continuousAt
    filter_upwards [hc.eventually_ne hz] with v hv
    have hchart : chartAt (ComplexModel 1) (tauP1 (OnePoint.some z)) = p1Chart0 := by
      change chartAt (ComplexModel 1) (if z = 0 then ∞ else OnePoint.some (star z)⁻¹) = p1Chart0
      rw [if_neg hz]; rfl
    rw [Function.comp_apply, Function.comp_apply, hchart]
    change p1Chart0 (tauP1 (OnePoint.some (v 0))) = _
    simp only [tauP1, hv, ↓reduceIte]; rfl
  have hd : HasDerivAt (fun w : ℂ => w⁻¹) (-(star z ^ 2)⁻¹) (star z) :=
    hasDerivAt_inv (star_ne_zero.mpr hz)
  have hfd : HasFDerivAt (fun v : ComplexModel 1 => (fun _ : Fin 1 => (star (v 0))⁻¹)) L
      (fun _ => z) := by
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    change HasFDerivAt (fun v : ComplexModel 1 => (star (v 0))⁻¹)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp L)
      (fun _ => z)
    have h1 := (hd.hasFDerivAt.restrictScalars ℝ).comp (fun _ : Fin 1 => z)
      ((Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1))).hasFDerivAt)
    have heqL : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp L =
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(star z ^ 2)⁻¹)).restrictScalars ℝ).comp
          (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1))) := by
      ext v; simp [L, conjCLM1_apply, mul_comm]
    rw [heqL]
    exact h1
  have hval : chartAt (ComplexModel 1) (OnePoint.some z) (OnePoint.some z) = fun _ => z := rfl
  exact (hasMFDerivAt_of_chart tauP1_continuous.continuousAt
    (by rw [hval]; exact hfd.congr_of_eventuallyEq hev)).mfderiv

private lemma tauP1_fix : {p : P1 | tauP1 p = p} = Set.range iotaP1 := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  induction p using OnePoint.rec with
  | infty =>
    constructor
    · intro h; exact absurd h (OnePoint.coe_ne_infty 0)
    · rintro ⟨x, hx⟩
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact absurd hx (OnePoint.coe_ne_infty _)
  | coe z =>
    constructor
    · intro h
      by_cases hz : z = 0
      · simp only [tauP1, hz, ↓reduceIte] at h
        exact absurd h (OnePoint.infty_ne_coe 0)
      · simp only [tauP1, hz, ↓reduceIte] at h
        have hinv : (star z)⁻¹ = z := OnePoint.coe_injective h
        have hnsq : Complex.normSq z = 1 := by
          have : z * star z = 1 :=
            (congrArg (· * star z) hinv.symm).trans (inv_mul_cancel₀ (star_ne_zero.mpr hz))
          rw [Complex.star_def, Complex.mul_conj] at this
          exact_mod_cast this
        have hnorm : ‖z‖ = 1 := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]
          have : z.re * z.re + z.im * z.im = 1 := by
            simpa [Complex.normSq_apply] using hnsq
          rw [show z.re ^ 2 + z.im ^ 2 = 1 from by nlinarith, Real.sqrt_one]
        refine ⟨qS1 (Complex.arg z), ?_⟩
        rw [iotaP1_qS1]
        congr 1
        have := Complex.norm_mul_exp_arg_mul_I z
        rw [hnorm, Complex.ofReal_one, one_mul] at this
        exact this
    · rintro ⟨x, hx⟩
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [iotaP1_qS1] at hx
      have hz : z = Complex.exp ((r : ℂ) * Complex.I) := (OnePoint.coe_injective hx).symm
      subst hz
      have hne : Complex.exp ((r : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      simp only [tauP1, hne, ↓reduceIte]
      congr 1
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg, inv_inv]

/-- Fubini-Study Kahler embedding of `S1` into `P1 = OnePoint ℂ`. -/
private noncomputable def E_sphere : CompactKahlerEmbedding X1 where
  M := P1
  instTop := inferInstance
  instT2 := inferInstance
  instCompact := inferInstance
  instConnected := inferInstance
  instChart := instChartedP1
  instComplexMan := instComplexManifoldP1
  instRealMan := instRealManifoldP1
  G := G_FS
  G_symm := fun p v w => by
    induction p using OnePoint.rec with
    | infty => simp [G_FS, euclC_symm]
    | coe z => simp [G_FS, euclC_symm]
  G_pos := fun p v hv => by
    induction p using OnePoint.rec with
    | infty => exact mul_pos (by norm_num) (euclC_pos v hv)
    | coe z => exact mul_pos (fsFactor_pos z) (euclC_pos v hv)
  G_hermitian := fun p v w => by
    induction p using OnePoint.rec with
    | infty => simp [G_FS, euclC_hermitian]
    | coe z => simp [G_FS, euclC_hermitian]
  G_analytic := fun e he => by
    rcases he with rfl | rfl
    · refine fsFactor_contDiff.contDiffOn.congr fun z _ => ?_
      simp only [complexMetricChart, mfderiv_p1Chart0_symm]
      ext v w; rfl
    · refine fsFactor_contDiff.contDiffOn.congr fun z _ => ?_
      by_cases hz : z 0 = 0
      · have hz0 : z = 0 := by ext i; fin_cases i; exact hz
        subst hz0
        simp only [complexMetricChart, mfderiv_p1ChartInf_symm_zero]
        ext v w
        change G_FS (if (0 : ComplexModel 1) 0 = 0 then ∞ else
          OnePoint.some ((0 : ComplexModel 1) 0)⁻¹) v w = fsFactor 0 * euclC v w
        simp [G_FS, fsFactor]
      · simp only [complexMetricChart, mfderiv_p1ChartInf_symm_ne_zero z hz]
        ext v w
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul]
        change G_FS (if z 0 = 0 then ∞ else OnePoint.some (z 0)⁻¹)
          (-(z 0 ^ 2)⁻¹ • v) (-(z 0 ^ 2)⁻¹ • w) = fsFactor (z 0) * euclC v w
        simp only [hz, ↓reduceIte, G_FS, smul_apply, smul_eq_mul]
        rw [show (-(z 0 ^ 2)⁻¹ • v) = (fun i => -(z 0 ^ 2)⁻¹ * v i) from rfl,
            show (-(z 0 ^ 2)⁻¹ • w) = (fun i => -(z 0 ^ 2)⁻¹ * w i) from rfl,
            euclC_mul_complex]
        have hnsq_pos : 0 < Complex.normSq (z 0) := Complex.normSq_pos.mpr hz
        have hnsq_ne : Complex.normSq (z 0) ≠ 0 := ne_of_gt hnsq_pos
        have h1 : Complex.normSq (-(z 0 ^ 2)⁻¹) = (Complex.normSq (z 0) ^ 2)⁻¹ := by
          rw [Complex.normSq_neg, map_inv₀, map_pow]
        have h2 : fsFactor (z 0)⁻¹ * (Complex.normSq (z 0) ^ 2)⁻¹ = fsFactor (z 0) := by
          unfold fsFactor
          rw [map_inv₀]
          field_simp [hnsq_ne]
          ring
        rw [h1, ← mul_assoc, h2]
  G_kahler := fun e _ z _ => alt3_complexModel1_eq_zero _
  iota := iotaP1
  iota_analytic := iotaP1_analytic
  iota_embedding := (iotaP1_continuous.isClosedEmbedding iotaP1_injective).isEmbedding
  iota_isometric := fun x v w => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective (x : S1)
    change G_FS (iotaP1 (qS1 r)) ((mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaP1 (qS1 r)) v)
      ((mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaP1 (qS1 r)) w) = euclR v w
    rw [mfderiv_iotaP1, iotaP1_qS1]
    change fsFactor (Complex.exp ((r : ℂ) * Complex.I)) *
      euclC (expDerivCLM (s1Rep (qS1 r)) v) (expDerivCLM (s1Rep (qS1 r)) w) = euclR v w
    have hnsq_r : Complex.normSq (Complex.exp ((r : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    have hnsq_rep : Complex.normSq (Complex.exp ((s1Rep (qS1 r) : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    have hfs1 : fsFactor (Complex.exp ((r : ℂ) * Complex.I)) = 1 := by
      unfold fsFactor; rw [hnsq_r]; norm_num
    rw [hfs1, one_mul,
      show expDerivCLM (s1Rep (qS1 r)) v =
        fun i => (Complex.I * Complex.exp ((s1Rep (qS1 r) : ℂ) * Complex.I)) * (v i : ℂ)
        from by ext i; fin_cases i; simp [expDerivCLM_apply],
      show expDerivCLM (s1Rep (qS1 r)) w =
        fun i => (Complex.I * Complex.exp ((s1Rep (qS1 r) : ℂ) * Complex.I)) * (w i : ℂ)
        from by ext i; fin_cases i; simp [expDerivCLM_apply],
      euclC_mul_complex, map_mul, Complex.normSq_I, hnsq_rep, mul_one, one_mul]
    simp [euclC_apply, euclR_apply]
  iota_totallyReal := fun x v w h => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective (x : S1)
    let L : RealModel 1 →L[ℝ] ComplexModel 1 :=
      mfderiv 𝓘(ℝ, RealModel 1) 𝓘(ℝ, ComplexModel 1) iotaP1 (qS1 r)
    have hL : L = expDerivCLM (s1Rep (qS1 r)) := mfderiv_iotaP1 (qS1 r)
    have h' : L v = Complex.I • L w := h
    rw [hL] at h'
    have h0 := congrFun h' 0
    simp only [expDerivCLM_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hne : Complex.I * Complex.exp ((s1Rep (qS1 r) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    have heq : (v 0 : ℂ) = Complex.I * (w 0 : ℂ) := by
      have : (Complex.I * Complex.exp ((s1Rep (qS1 r) : ℂ) * Complex.I)) * (v 0 : ℂ) =
          (Complex.I * Complex.exp ((s1Rep (qS1 r) : ℂ) * Complex.I)) *
            (Complex.I * (w 0 : ℂ)) := by
        linear_combination h0
      exact mul_left_cancel₀ hne this
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im] at hre him
    exact ⟨by ext i; fin_cases i; change v 0 = 0; linarith,
           by ext i; fin_cases i; change w 0 = 0; linarith⟩
  tau := tauP1
  tau_analytic := tauP1_analytic
  tau_invol := tauP1_invol
  tau_antiholomorphic := fun p v => by
    dsimp only []
    induction p using OnePoint.rec with
    | infty =>
      rw [mfderiv_tauP1_infty]
      ext i; fin_cases i; simp [conjCLM1_apply]
    | coe z =>
      by_cases hz : z = 0
      · subst hz
        rw [mfderiv_tauP1_zero]
        ext i; fin_cases i; simp [conjCLM1_apply]
      · rw [mfderiv_tauP1_ne_zero z hz]
        ext i; fin_cases i
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          smul_apply, ContinuousLinearMap.id_apply, conjCLM1_apply,
          Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_I]
        ring
  tau_isometric := fun p v w => by
    dsimp only []
    induction p using OnePoint.rec with
    | infty =>
      rw [mfderiv_tauP1_infty]
      change fsFactor 0 * euclC (conjCLM1 v) (conjCLM1 w) = 4 * euclC v w
      rw [show fsFactor 0 = 4 from by simp [fsFactor],
          show conjCLM1 v = fun i => star (v i) from by ext i; fin_cases i; rfl,
          show conjCLM1 w = fun i => star (w i) from by ext i; fin_cases i; rfl,
          euclC_conj]
    | coe z =>
      by_cases hz : z = 0
      · subst hz
        rw [mfderiv_tauP1_zero]
        have htau0 : tauP1 (OnePoint.some 0) = ∞ := by simp [tauP1]
        rw [htau0]
        change 4 * euclC (conjCLM1 v) (conjCLM1 w) = fsFactor 0 * euclC v w
        rw [show fsFactor 0 = 4 from by simp [fsFactor],
            show conjCLM1 v = fun i => star (v i) from by ext i; fin_cases i; rfl,
            show conjCLM1 w = fun i => star (w i) from by ext i; fin_cases i; rfl,
            euclC_conj]
      · rw [mfderiv_tauP1_ne_zero z hz]
        change G_FS (if z = 0 then ∞ else OnePoint.some (star z)⁻¹)
          (fun _ => -(star z ^ 2)⁻¹ * star (v 0))
          (fun _ => -(star z ^ 2)⁻¹ * star (w 0)) =
          fsFactor z * euclC v w
        simp only [hz, ↓reduceIte, G_FS, smul_apply, smul_eq_mul]
        rw [show (fun _ : Fin 1 => -(star z ^ 2)⁻¹ * star (v 0)) =
              fun i => -(star z ^ 2)⁻¹ * star (v i) from by ext i; fin_cases i; rfl,
            show (fun _ : Fin 1 => -(star z ^ 2)⁻¹ * star (w 0)) =
              fun i => -(star z ^ 2)⁻¹ * star (w i) from by ext i; fin_cases i; rfl,
            euclC_mul_complex, euclC_conj]
        have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
        have hnsq_ne : Complex.normSq z ≠ 0 := ne_of_gt hnsq_pos
        have hstar : Complex.normSq (star z) = Complex.normSq z := by simp
        have h1 : Complex.normSq (-(star z ^ 2)⁻¹) = (Complex.normSq z ^ 2)⁻¹ := by
          rw [Complex.normSq_neg, map_inv₀, map_pow, hstar]
        have h2 : fsFactor (star z)⁻¹ * (Complex.normSq z ^ 2)⁻¹ = fsFactor z := by
          unfold fsFactor
          rw [map_inv₀, hstar]
          field_simp [hnsq_ne]
          ring
        rw [h1, ← mul_assoc, h2]
  tau_fix := tauP1_fix

/-! ### Section 8: Disproof of `CompactGlobalUniqueness` (`¬ Nonempty (P1 ≃ₜ T2)`) -/

/-- Any continuous function `ψ : ℝ → ℝ` with `∀ t, exp (ψ t * I) = 1` is constant (by 1D IVT). -/
private lemma const_of_exp_mul_I_eq_one {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hexp : ∀ t : ℝ, Complex.exp ((ψ t : ℂ) * Complex.I) = 1) :
    ∀ t : ℝ, ψ t = ψ 0 := by
  intro t
  by_contra hne
  have hdiff : Complex.exp (((ψ t - ψ 0 : ℝ) : ℂ) * Complex.I) = 1 := by
    have : ((ψ t - ψ 0 : ℝ) : ℂ) * Complex.I =
        (ψ t : ℂ) * Complex.I - (ψ 0 : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_sub, hexp t, hexp 0, div_one]
  rcases Complex.exp_eq_one_iff.mp hdiff with ⟨k, hk⟩
  have hreal : ψ t - ψ 0 = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at this
    linarith
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0; simp at hreal; exact hne (by linarith)
  have hit : ∃ s : ℝ, ψ s = ψ 0 + Real.pi ∨ ψ s = ψ 0 - Real.pi := by
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · have hle : ψ t ≤ ψ 0 - Real.pi := by
        have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [Real.pi_pos]
      have hmem : ψ 0 - Real.pi ∈ Set.Icc (ψ t) (ψ 0) := ⟨hle, by linarith [Real.pi_pos]⟩
      rcases (isPreconnected_univ.intermediate_value (Set.mem_univ t) (Set.mem_univ 0)
        hcont.continuousOn) hmem with ⟨s, _, hs⟩
      exact ⟨s, Or.inr hs⟩
    · have hge : ψ 0 + Real.pi ≤ ψ t := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
        nlinarith [Real.pi_pos]
      have hmem : ψ 0 + Real.pi ∈ Set.Icc (ψ 0) (ψ t) := ⟨by linarith [Real.pi_pos], hge⟩
      rcases (isPreconnected_univ.intermediate_value (Set.mem_univ 0) (Set.mem_univ t)
        hcont.continuousOn) hmem with ⟨s, _, hs⟩
      exact ⟨s, Or.inl hs⟩
  rcases hit with ⟨s, hs | hs⟩
  · have hbad := hexp s
    rw [hs] at hbad
    have : ((ψ 0 + Real.pi : ℝ) : ℂ) * Complex.I =
        (ψ 0 : ℂ) * Complex.I + Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, hexp 0, Complex.exp_pi_mul_I, one_mul] at hbad
    norm_num at hbad
  · have hbad := hexp s
    rw [hs] at hbad
    have : ((ψ 0 - Real.pi : ℝ) : ℂ) * Complex.I =
        (ψ 0 : ℂ) * Complex.I - Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_sub, hexp 0, Complex.exp_pi_mul_I, div_neg, div_one] at hbad
    norm_num at hbad

/-- Radial `N`-step continuous `arg`-lift on the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
private lemma lift_unit_disk {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_norm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ = 1) :
    ∃ g : ℂ → ℝ, ContinuousOn g (Metric.closedBall 0 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Complex.exp ((g z : ℂ) * Complex.I) = f z := by
  have hunif : UniformContinuousOn f (Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hf_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  rcases hunif 1 zero_lt_one with ⟨δ, hδ, hδ_spec⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this
    have : 0 < 1 / δ := div_pos zero_lt_one hδ
    linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_real]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  let pt : ℕ → ℂ → ℂ := fun k z => (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) * z
  have hpt_mem : ∀ k ≤ N, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, pt k z ∈ Metric.closedBall 0 1 := by
    intro k hk z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    simp only [pt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hN_real.le)]
    have hle : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hk)
    nlinarith [norm_nonneg z]
  have hslit : ∀ k < N, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      f (pt (k + 1) z) / f (pt k z) ∈ Complex.slitPlane := by
    intro k hk z hz
    have h1 := hpt_mem (k + 1) hk z hz
    have h0 := hpt_mem k (le_of_lt hk) z hz
    have hdist : dist (pt (k + 1) z) (pt k z) < δ := by
      have : pt (k + 1) z - pt k z = (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * z := by
        simp only [pt, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg zero_le_one hN_real.le)]
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hle : (1 : ℝ) / (N : ℝ) * ‖z‖ ≤ 1 / (N : ℝ) := by
        nlinarith [div_nonneg zero_le_one hN_real.le]
      exact lt_of_le_of_lt hle hstep_lt
    have hfdist : dist (f (pt (k + 1) z)) (f (pt k z)) < 1 := hδ_spec _ h1 _ h0 hdist
    have hfn0 : ‖f (pt k z)‖ = 1 := hf_norm _ h0
    have hfne : f (pt k z) ≠ 0 := by intro he; rw [he, norm_zero] at hfn0; norm_num at hfn0
    have hdiv_dist : ‖f (pt (k + 1) z) / f (pt k z) - 1‖ < 1 := by
      rw [div_sub_one hfne, norm_div, hfn0, div_one]
      simpa [dist_eq_norm] using hfdist
    rw [Complex.mem_slitPlane_iff]
    left
    have hre_abs : |(f (pt (k + 1) z) / f (pt k z) - 1).re| < 1 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hdiv_dist
    have := (abs_lt.mp hre_abs).1
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  let g : ℂ → ℝ := fun z =>
    Complex.arg (f 0) + ∑ k ∈ Finset.range N, Complex.arg (f (pt (k + 1) z) / f (pt k z))
  refine ⟨g, ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun k hk => ?_)
    have hklt : k < N := Finset.mem_range.mp hk
    intro z hz
    have hpt1_cont : ContinuousWithinAt (fun w => f (pt (k + 1) w)) (Metric.closedBall 0 1) z :=
      (hf_cont _ (hpt_mem (k + 1) hklt z hz)).comp
        (continuous_const.mul continuous_id).continuousWithinAt
          (fun w hw => hpt_mem (k + 1) hklt w hw)
    have hpt0_cont : ContinuousWithinAt (fun w => f (pt k w)) (Metric.closedBall 0 1) z :=
      (hf_cont _ (hpt_mem k (le_of_lt hklt) z hz)).comp
        (continuous_const.mul continuous_id).continuousWithinAt
        (fun w hw => hpt_mem k (le_of_lt hklt) w hw)
    have hfn0 : f (pt k z) ≠ 0 := by
      intro he; have := hf_norm _ (hpt_mem k (le_of_lt hklt) z hz); rw [he, norm_zero] at this
      norm_num at this
    have hdiv : ContinuousWithinAt (fun w => f (pt (k + 1) w) / f (pt k w))
        (Metric.closedBall 0 1) z := hpt1_cont.div hpt0_cont hfn0
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun w => f (pt (k + 1) w) / f (pt k w))
      (Complex.continuousAt_arg (hslit k hklt z hz)) hdiv
  · intro z hz
    have hexp_arg : ∀ u : ℂ, ‖u‖ = 1 → Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
      intro u hu
      have := Complex.norm_mul_exp_arg_mul_I u
      rw [hu, Complex.ofReal_one, one_mul] at this
      exact this
    have h0_mem : (0 : ℂ) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
    simp only [g, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul,
      Complex.exp_add, Complex.exp_sum]
    rw [hexp_arg (f 0) (hf_norm 0 h0_mem)]
    have hprod : ∏ k ∈ Finset.range N,
        Complex.exp ((Complex.arg (f (pt (k + 1) z) / f (pt k z)) : ℂ) * Complex.I) =
        ∏ k ∈ Finset.range N, (f (pt (k + 1) z) / f (pt k z)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hklt : k < N := Finset.mem_range.mp hk
      refine hexp_arg _ ?_
      rw [norm_div, hf_norm _ (hpt_mem (k + 1) hklt z hz),
          hf_norm _ (hpt_mem k (le_of_lt hklt) z hz), div_one]
    rw [hprod]
    have htele : f 0 * ∏ k ∈ Finset.range N, (f (pt (k + 1) z) / f (pt k z)) = f (pt N z) := by
      have hne_all : ∀ k ≤ N, f (pt k z) ≠ 0 := fun k hk he => by
        have := hf_norm _ (hpt_mem k hk z hz); rw [he, norm_zero] at this; norm_num at this
      have hind : ∀ m ≤ N,
          f (pt 0 z) * ∏ k ∈ Finset.range m, (f (pt (k + 1) z) / f (pt k z)) = f (pt m z) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ih (Nat.le_of_succ_le hm),
            mul_div_cancel₀ _ (hne_all m (Nat.le_of_succ_le hm))]
      have hpt0 : pt 0 z = 0 := by simp [pt]
      simpa [hpt0] using hind N le_rfl
    rw [htele]
    have hptN : pt N z = z := by
      dsimp only [pt]
      rw [div_self (ne_of_gt hN_real), Complex.ofReal_one, one_mul]
    rw [hptN]

/-- Every continuous map `f : P1 → ℂ` with `‖f p‖ = 1` lifts continuously to `g : P1 → ℝ`. -/
private lemma lift_P1 {f : P1 → ℂ} (hf_cont : Continuous f) (hf_norm : ∀ p : P1, ‖f p‖ = 1) :
    ∃ g : P1 → ℝ, Continuous g ∧ ∀ p : P1, Complex.exp ((g p : ℂ) * Complex.I) = f p := by
  let f₀ : ℂ → ℂ := fun z => f (OnePoint.some z)
  let f_inf : ℂ → ℂ := fun w => f (p1ChartInf.symm (fun _ => w))
  have hf₀_cont : ContinuousOn f₀ (Metric.closedBall 0 1) :=
    (hf_cont.comp OnePoint.continuous_coe).continuousOn
  have hf_inf_cont : ContinuousOn f_inf (Metric.closedBall 0 1) := by
    have h1 : Continuous (fun w : ℂ => (fun _ : Fin 1 => w)) := continuous_pi fun _ => continuous_id
    exact (hf_cont.comp
      (p1ChartInf.symm.continuousOn.comp_continuous h1 (fun _ => Set.mem_univ _))).continuousOn
  rcases lift_unit_disk hf₀_cont (fun z _ => hf_norm _) with ⟨g₀, hg₀_cont, hg₀_exp⟩
  rcases lift_unit_disk hf_inf_cont (fun w _ => hf_norm _) with ⟨g_inf, hg_inf_cont, hg_inf_exp⟩
  -- Compare `g₀` and `g_inf` on the equator `|z| = 1`: `p1ChartInf.symm (fun _ => z⁻¹) = some z`.
  let ψ : ℝ → ℝ := fun θ =>
    g₀ (Complex.exp ((θ : ℂ) * Complex.I)) - g_inf (Complex.exp (-(θ : ℂ) * Complex.I))
  have hψ_cont : Continuous ψ := by
    have he1 : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have he2 : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
    have hmem1 : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro θ; rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hmem2 : ∀ θ : ℝ, Complex.exp (-(θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro θ
      rw [Metric.mem_closedBall, dist_zero_right,
        show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I
          from by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    exact (hg₀_cont.comp_continuous he1 hmem1).sub (hg_inf_cont.comp_continuous he2 hmem2)
  have hψ_exp : ∀ θ : ℝ, Complex.exp ((ψ θ : ℂ) * Complex.I) = 1 := by
    intro θ
    have hmem1 : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hmem2 : Complex.exp (-(θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right,
        show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I
          from by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have : (ψ θ : ℂ) * Complex.I =
        (g₀ (Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) * Complex.I -
        (g_inf (Complex.exp (-(θ : ℂ) * Complex.I)) : ℂ) * Complex.I := by
      simp only [ψ]; push_cast; ring
    rw [this, Complex.exp_sub, hg₀_exp _ hmem1, hg_inf_exp _ hmem2]
    have hpt :
        f_inf (Complex.exp (-(θ : ℂ) * Complex.I)) = f₀ (Complex.exp ((θ : ℂ) * Complex.I)) := by
      change f (if Complex.exp (-(θ : ℂ) * Complex.I) = 0 then ∞ else
        OnePoint.some (Complex.exp (-(θ : ℂ) * Complex.I))⁻¹) =
        f (OnePoint.some (Complex.exp ((θ : ℂ) * Complex.I)))
      rw [if_neg (Complex.exp_ne_zero _), neg_mul, Complex.exp_neg, inv_inv]
    rw [hpt, div_self (by
      intro he; have := hf_norm (OnePoint.some (Complex.exp ((θ : ℂ) * Complex.I)));
      rw [show f₀ _ = f _ from rfl] at he; rw [he, norm_zero] at this; norm_num at this)]
  have hψ_const := const_of_exp_mul_I_eq_one hψ_cont hψ_exp
  let c : ℝ := ψ 0
  have hc_exp : Complex.exp ((c : ℂ) * Complex.I) = 1 := hψ_exp 0
  -- Glue `g₀` on `D₀ = {OnePoint.some z | ‖z‖ ≤ 1}` and `g_inf + c` on
  -- `D_∞ = {∞} ∪ {OnePoint.some z | ‖z‖ ≥ 1}`.
  let D₀ : Set P1 := ((↑) : ℂ → P1) '' Metric.closedBall 0 1
  let D_inf : Set P1 := {∞} ∪ ((↑) : ℂ → P1) '' {z : ℂ | 1 ≤ ‖z‖}
  have hD₀_closed : IsClosed D₀ :=
    (isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe |>.isClosed
  have hD_inf_closed : IsClosed D_inf := by
    rw [← isOpen_compl_iff]
    have : D_infᶜ = ((↑) : ℂ → P1) '' Metric.ball (0 : ℂ) 1 := by
      ext p
      induction p using OnePoint.rec with
      | infty => simp [D_inf]
      | coe z => simp [D_inf, Metric.mem_ball, dist_zero_right]
    rw [this]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  let g : P1 → ℝ := fun p =>
    match p with
    | ∞ => g_inf 0 + c
    | OnePoint.some z => if ‖z‖ ≤ 1 then g₀ z else g_inf z⁻¹ + c
  have hagree : ∀ z : ℂ, ‖z‖ = 1 → g₀ z = g_inf z⁻¹ + c := by
    intro z hz
    have hrepr : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hinv : z⁻¹ = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
      calc z⁻¹ = (Complex.exp ((Complex.arg z : ℂ) * Complex.I))⁻¹ := congrArg Inv.inv hrepr
        _ = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by rw [neg_mul, Complex.exp_neg]
    have h := hψ_const (Complex.arg z)
    change g₀ (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) -
      g_inf (Complex.exp (-(Complex.arg z : ℂ) * Complex.I)) = c at h
    rw [← hrepr, ← hinv] at h
    linarith
  refine ⟨g, ?_, ?_⟩
  · -- Continuity via pasting on the two closed sets `D₀` and `D_inf` covering `P1`.
    have hcov : D₀ ∪ D_inf = Set.univ := by
      ext p
      induction p using OnePoint.rec with
      | infty => simp [D_inf]
      | coe z =>
        simp only [Set.mem_union, Set.mem_univ, iff_true, D₀, D_inf, Set.mem_image,
          Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq, OnePoint.coe_eq_coe,
          exists_eq_right]
        rcases le_total ‖z‖ 1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    have hg_D₀ : ContinuousOn g D₀ := by
      have h1 : ContinuousOn (fun p : P1 => g₀ ((p1Chart0 p) 0)) D₀ := by
        have hsub : D₀ ⊆ p1Chart0.source := by rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
        exact hg₀_cont.comp ((continuous_apply 0).continuousOn.comp
          (p1Chart0.continuousOn.mono hsub) (fun _ _ => Set.mem_univ _))
          (by rintro _ ⟨z, hz, rfl⟩; exact hz)
      refine h1.congr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      simp [g, hz, p1Chart0]
    have hg_D_inf : ContinuousOn g D_inf := by
      have hsub : D_inf ⊆ p1ChartInf.source := by
        rintro p (rfl | ⟨z, hz, rfl⟩)
        · exact Set.mem_union_left _ (Set.mem_singleton _)
        · refine Set.mem_union_right _ ⟨z, ?_, rfl⟩
          intro h0
          rw [Set.mem_singleton_iff] at h0
          rw [Set.mem_ofPred_eq, h0, norm_zero] at hz
          norm_num at hz
      have h1 : ContinuousOn (fun p : P1 => g_inf ((p1ChartInf p) 0) + c) D_inf := by
        refine (hg_inf_cont.comp ((continuous_apply 0).continuousOn.comp
          (p1ChartInf.continuousOn.mono hsub) (fun _ _ => Set.mem_univ _)) ?_).add
          continuousOn_const
        rintro p (rfl | ⟨z, hz, rfl⟩)
        · exact Metric.mem_closedBall_self zero_le_one
        · change z⁻¹ ∈ Metric.closedBall 0 1
          rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
          exact inv_le_one_of_one_le₀ hz
      refine h1.congr ?_
      rintro p (rfl | ⟨z, hz, rfl⟩)
      · simp [g, p1ChartInf]
      · by_cases hle : ‖z‖ ≤ 1
        · have heq : ‖z‖ = 1 := le_antisymm hle hz
          simp [g, hle, p1ChartInf, hagree z heq]
        · simp [g, hle, p1ChartInf]
    rw [← continuousOn_univ, ← hcov]
    exact hg_D₀.union_of_isClosed hg_D_inf hD₀_closed hD_inf_closed
  · intro p
    induction p using OnePoint.rec with
    | infty =>
      simp only [g, Complex.ofReal_add, add_mul, Complex.exp_add, hc_exp, mul_one]
      have := hg_inf_exp 0 (Metric.mem_closedBall_self zero_le_one)
      simpa [f_inf, p1ChartInf] using this
    | coe z =>
      by_cases hle : ‖z‖ ≤ 1
      · simp only [g, hle, ↓reduceIte]
        exact hg₀_exp z (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
      · simp only [g, hle, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add, hc_exp,
          mul_one]
        have hz1 : 1 ≤ ‖z‖ := le_of_not_ge hle
        have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; norm_num at hz1
        have hmem : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
          exact inv_le_one_of_one_le₀ hz1
        have := hg_inf_exp z⁻¹ hmem
        simpa [f_inf, p1ChartInf, inv_ne_zero hz0] using this

private lemma not_homeomorph_P1_T2 : ¬ Nonempty (P1 ≃ₜ T2) := by
  rintro ⟨h⟩
  -- Define `q : T2 → ℂ`, `q([z]) = exp ((z.re - z.im) * I)` (continuous with `‖q‖ = 1`).
  let q : T2 → ℂ := Quotient.lift (fun z : ℂ => Complex.exp (((z.re - z.im : ℝ) : ℂ) * Complex.I))
    (by
      intro z₁ z₂ hrel
      have hmem : -z₁ + z₂ ∈ rhoLattice := QuotientAddGroup.eq.mp (Quotient.sound hrel)
      rcases hmem with ⟨m, n, heq⟩
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero] at hre
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
      have hdiff : z₂.re - z₂.im = (z₁.re - z₁.im) + (m : ℝ) * (2 * Real.pi) := by
        push_cast at hre; linarith
      rw [hdiff]
      have : (((z₁.re - z₁.im) + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          ((z₁.re - z₁.im : ℝ) : ℂ) * Complex.I + (m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
  have hq_cont : Continuous q :=
    continuous_quot_lift _ (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (Complex.continuous_re.sub Complex.continuous_im)).mul
        continuous_const))
  have hq_norm : ∀ p : T2, ‖q p‖ = 1 := by
    intro p
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
    exact Complex.norm_exp_ofReal_mul_I (z.re - z.im)
  rcases lift_P1 (hq_cont.comp h.continuous) (fun p => hq_norm (h p)) with ⟨g, hg_cont, hg_exp⟩
  -- Pull back `g ∘ h.symm` along the loop `t ↦ qT2 (t : ℂ)` (`t ∈ ℝ`).
  let ψ : ℝ → ℝ := fun t => g (h.symm (qT2 (t : ℂ))) - t
  have hψ_cont : Continuous ψ :=
    (hg_cont.comp (h.symm.continuous.comp (continuous_quot_mk.comp Complex.continuous_ofReal))).sub
      continuous_id
  have hψ_exp : ∀ t : ℝ, Complex.exp ((ψ t : ℂ) * Complex.I) = 1 := by
    intro t
    have : (ψ t : ℂ) * Complex.I =
        (g (h.symm (qT2 (t : ℂ))) : ℂ) * Complex.I - (t : ℂ) * Complex.I := by
      simp only [ψ]; push_cast; ring
    rw [this, Complex.exp_sub, hg_exp]
    dsimp only [Function.comp_apply]
    rw [h.apply_symm_apply]
    change Complex.exp (((((t : ℂ).re - (t : ℂ).im : ℝ) : ℂ) * Complex.I)) /
      Complex.exp ((t : ℂ) * Complex.I) = 1
    simp
  have hconst := const_of_exp_mul_I_eq_one hψ_cont hψ_exp (2 * Real.pi)
  have hq2pi : qT2 ((2 * Real.pi : ℝ) : ℂ) = qT2 (0 : ℂ) := by
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq]
    refine ⟨-1, 0, ?_⟩
    simp
  simp only [ψ, hq2pi, Complex.ofReal_zero, sub_zero] at hconst
  linarith [Real.pi_pos]

private lemma not_compactGlobalUniqueness : ¬ CompactGlobalUniqueness := by
  intro h
  exact not_homeomorph_P1_T2 (h 1 X1 E_sphere E_flat)

private lemma not_germUniqueness : ¬ GermUniqueness := by
  intro h
  exact not_germIso_flat_curved (h 1 X1 E_flat E_curved)

end MO325588Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325588.main) := by
  rintro (h1 | h2)
  · exact MO325588Proof.not_germUniqueness h1
  · exact MO325588Proof.not_compactGlobalUniqueness h2
