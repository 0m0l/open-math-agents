import OMAStatements.S_mo_242028
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.P242028

/-- Abstract weak-null criterion. -/
lemma weak_null {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u : ℕ → X) (C : ℝ)
    (hC : 0 ≤ C)
    (h : ∀ (S : Finset ℕ) (c : ℕ → ℝ), ‖∑ i ∈ S, c i • u i‖ ^ 2 ≤ C * ∑ i ∈ S, c i ^ 2)
    (ℓ : X →L[ℝ] ℝ) : Tendsto (fun m => ℓ (u m)) atTop (𝓝 0) := by
  have hb : ∀ S : Finset ℕ, ∑ i ∈ S, (ℓ (u i)) ^ 2 ≤ ‖ℓ‖ ^ 2 * C := by
    intro S
    set A : ℝ := ∑ i ∈ S, (ℓ (u i)) ^ 2 with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : A = ℓ (∑ i ∈ S, ℓ (u i) • u i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, sq]
    have h2 : |A| ≤ ‖ℓ‖ * ‖∑ i ∈ S, ℓ (u i) • u i‖ := by
      rw [h1]; exact ℓ.le_opNorm _
    have h3 := h S (fun i => ℓ (u i))
    have h4 : A ^ 2 ≤ ‖ℓ‖ ^ 2 * (C * A) := by
      have : A ^ 2 ≤ (‖ℓ‖ * ‖∑ i ∈ S, ℓ (u i) • u i‖) ^ 2 := by
        rw [← sq_abs A]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [mul_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
    rcases hA0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have : A * A ≤ (‖ℓ‖ ^ 2 * C) * A := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have hs : Summable fun i => (ℓ (u i)) ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) hb
  have ht := hs.tendsto_atTop_zero
  have ht2 : Tendsto (fun i => Real.sqrt ((ℓ (u i)) ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp ht
    simpa [Function.comp_def] using this
  simp only [Real.sqrt_sq_eq_abs] at ht2
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr ht2

lemma eLpNorm_two_sq {α W : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup W] (h : α → W) :
    eLpNorm h 2 μ ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := h) (p := 2) (by norm_num)
  simpa using this

lemma toLp_sum_aux {α W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℕ → α → W) (hf : ∀ i, MemLp (f i) 2 μ) (c : ℕ → ℝ) (S : Finset ℕ) :
    ∃ hg : MemLp (fun x => ∑ i ∈ S, c i • f i x) 2 μ,
      ∑ i ∈ S, c i • (hf i).toLp (f i) = hg.toLp _ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simp only [Finset.sum_empty]
    exact (MemLp.toLp_zero _).symm
  | insert j S hj ih =>
    obtain ⟨hg, hgeq⟩ := ih
    have hnew : MemLp (fun x => ∑ i ∈ insert j S, c i • f i x) 2 μ := by
      have := ((hf j).const_smul (c j)).add hg
      have heq : (fun x => ∑ i ∈ insert j S, c i • f i x) =
          c j • f j + fun x => ∑ i ∈ S, c i • f i x := by
        funext x
        simp [Finset.sum_insert hj]
      rw [heq]
      exact this
    refine ⟨hnew, ?_⟩
    rw [Finset.sum_insert hj, hgeq, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq ?_)
    funext x
    simp [Finset.sum_insert hj]

lemma L2_disjoint_sum {α W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℕ → α → W) (hf : ∀ i, MemLp (f i) 2 μ)
    (hdisj : ∀ i j, i ≠ j → ∀ x, f i x = 0 ∨ f j x = 0)
    (K : ℝ) (hK : ∀ i, ‖(hf i).toLp (f i)‖ ^ 2 ≤ K)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ S, c i • (hf i).toLp (f i)‖ ^ 2 ≤ K * ∑ i ∈ S, c i ^ 2 := by
  classical
  obtain ⟨hg, hgeq⟩ := toLp_sum_aux f hf c S
  rw [hgeq, Lp.norm_toLp]
  have hpt : ∀ x, ‖∑ i ∈ S, c i • f i x‖ₑ ^ 2 ≤ ∑ i ∈ S, ‖c i‖ₑ ^ 2 * ‖f i x‖ₑ ^ 2 := by
    intro x
    by_cases hx : ∃ j ∈ S, f j x ≠ 0
    · obtain ⟨j, hj, hjx⟩ := hx
      have hsum : ∑ i ∈ S, c i • f i x = c j • f j x := by
        refine Finset.sum_eq_single_of_mem j hj fun i _ hij => ?_
        rcases hdisj i j hij x with h | h
        · simp [h]
        · exact absurd h hjx
      rw [hsum, enorm_smul, mul_pow]
      exact Finset.single_le_sum (f := fun i => ‖c i‖ₑ ^ 2 * ‖f i x‖ₑ ^ 2)
        (fun _ _ => by simp) hj
    · push Not at hx
      have hsum : ∑ i ∈ S, c i • f i x = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hx i hi]
      simp [hsum]
  have hE : eLpNorm (fun x => ∑ i ∈ S, c i • f i x) 2 μ ^ 2 ≤
      ∑ i ∈ S, ‖c i‖ₑ ^ 2 * eLpNorm (f i) 2 μ ^ 2 := by
    rw [eLpNorm_two_sq]
    calc ∫⁻ x, ‖∑ i ∈ S, c i • f i x‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ x, ∑ i ∈ S, ‖c i‖ₑ ^ 2 * ‖f i x‖ₑ ^ 2 ∂μ := lintegral_mono hpt
      _ = ∑ i ∈ S, ∫⁻ x, ‖c i‖ₑ ^ 2 * ‖f i x‖ₑ ^ 2 ∂μ := by
          refine lintegral_finsetSum' S fun i _ => ?_
          exact ((hf i).1.enorm.pow_const 2).const_mul _
      _ = ∑ i ∈ S, ‖c i‖ₑ ^ 2 * eLpNorm (f i) 2 μ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul' _ _ (by simp), eLpNorm_two_sq]
  have hfin : ∀ i ∈ S, ‖c i‖ₑ ^ 2 * eLpNorm (f i) 2 μ ^ 2 ≠ ∞ := by
    intro i _
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (hf i).2.ne)
  have hR := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hE
  rw [ENNReal.toReal_pow, ENNReal.toReal_sum hfin] at hR
  refine hR.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm,
    ← Lp.norm_toLp (f i) (hf i), Real.norm_eq_abs, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK i) (sq_nonneg _)


abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- rotation by a right angle -/
noncomputable def J : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    - (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

noncomputable def phi (x : E2) : E2 := expNegInvGlue (1 - ‖x‖ ^ 2) • J x

lemma phi_contDiff : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) phi := by
  unfold phi
  exact (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).smul J.contDiff

lemma phi_supp (x : E2) (hx : phi x ≠ 0) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  apply hx
  unfold phi
  rw [expNegInvGlue.zero_of_nonpos, zero_smul]
  nlinarith [norm_nonneg x]

lemma trace_E2 (A : E2 →ₗ[ℝ] E2) :
    LinearMap.trace ℝ E2 A =
      (A (EuclideanSpace.single 0 1)) 0 + (A (EuclideanSpace.single 1 1)) 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A,
    Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma phi_div (x : E2) : LinearMap.trace ℝ E2 (fderiv ℝ phi x).toLinearMap = 0 := by
  have h1 : HasFDerivAt (fun y : E2 => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub 1
  have h2 : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - ‖x‖ ^ 2)) (1 - ‖x‖ ^ 2) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have h3 := h2.comp_hasFDerivAt x h1
  have h4 := h3.smul (J.hasFDerivAt (x := x))
  have h5 : fderiv ℝ phi x = _ := h4.fderiv
  rw [h5, trace_E2]
  simp [J, EuclideanSpace.inner_single_right]
  ring


/-- centres of the translated copies -/
noncomputable def ctr (m : ℕ) : E2 := (3 * (m : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

lemma ctr_far {i j : ℕ} (hij : i ≠ j) : 2 < ‖ctr i - ctr j‖ := by
  unfold ctr
  rw [← sub_smul, norm_smul]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hz : ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
    have := Int.one_le_abs hz
    exact_mod_cast this
  have h2 : ‖(3 * (i : ℝ) - 3 * (j : ℝ))‖ = 3 * |(i : ℝ) - (j : ℝ)| := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    simp
  rw [h2]
  simp
  linarith

lemma disj_translate {W : Type*} [Zero W] (h : E2 → W) (hs : ∀ x, h x ≠ 0 → ‖x‖ ≤ 1)
    (i j : ℕ) (hij : i ≠ j) (x : E2) : h (x - ctr i) = 0 ∨ h (x - ctr j) = 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hs _ hcon.1
  have h2 := hs _ hcon.2
  have h3 := ctr_far hij
  have h4 : ‖ctr i - ctr j‖ ≤ ‖x - ctr j‖ + ‖x - ctr i‖ := by
    have : ctr i - ctr j = (x - ctr j) - (x - ctr i) := by abel
    rw [this]
    exact norm_sub_le _ _
  linarith

/-- the measure of the statement for the whole plane -/
noncomputable abbrev mu0 : Measure E2 := volume.restrict (Set.univ : Set E2)

lemma mp_sub (a : E2) : MeasurePreserving (fun x : E2 => x - a) mu0 mu0 := by
  have h : mu0 = (volume : Measure E2) := Measure.restrict_univ
  rw [h]
  exact measurePreserving_sub_right volume a

lemma memLp_translate {W : Type*} [NormedAddCommGroup W] {h : E2 → W} (hh : MemLp h 2 mu0)
    (a : E2) : MemLp (fun x => h (x - a)) 2 mu0 :=
  hh.comp_measurePreserving (mp_sub a)

lemma norm_translate {W : Type*} [NormedAddCommGroup W] {h : E2 → W} (hh : MemLp h 2 mu0)
    (a : E2) : ‖(memLp_translate hh a).toLp _‖ = ‖hh.toLp h‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_comp_measurePreserving hh.1 (mp_sub a)

lemma translate_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : E2 → W}
    (hh : MemLp h 2 mu0) (hs : ∀ x, h x ≠ 0 → ‖x‖ ≤ 1) (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ S, c i • (memLp_translate hh (ctr i)).toLp _‖ ^ 2 ≤
      ‖hh.toLp h‖ ^ 2 * ∑ i ∈ S, c i ^ 2 :=
  L2_disjoint_sum (fun i x => h (x - ctr i)) (fun i => memLp_translate hh (ctr i))
    (fun i j hij x => disj_translate h hs i j hij x) _
    (fun i => by rw [norm_translate hh (ctr i)]) S c

lemma phi_hcs : HasCompactSupport phi := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) 1) fun x hx => ?_
  by_contra hne
  exact hx (by simpa using phi_supp x hne)

lemma phi_memLp : MemLp phi 2 mu0 :=
  phi_contDiff.continuous.memLp_of_hasCompactSupport phi_hcs

lemma dphi_memLp : MemLp (fderiv ℝ phi) 2 mu0 :=
  (phi_contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (phi_hcs.fderiv (𝕜 := ℝ))

lemma dphi_supp (x : E2) (hx : fderiv ℝ phi x ≠ 0) : ‖x‖ ≤ 1 := by
  have h1 : x ∈ tsupport phi := support_fderiv_subset ℝ hx
  have h2 : tsupport phi ⊆ Metric.closedBall (0 : E2) 1 :=
    closure_minimal (fun y hy => by simpa using phi_supp y hy) Metric.isClosed_closedBall
  simpa using h2 h1

lemma isTestField_translate (a : E2) :
    OMA.S_mo_242028.IsTestField (Set.univ : Set E2) (fun x => phi (x - a)) := by
  have hc : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun x : E2 => x - a) :=
    contDiff_id.sub contDiff_const
  refine ⟨phi_contDiff.comp hc, ?_, Set.subset_univ _, fun x => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall a 1) fun x hx => ?_
    by_contra hne
    exact hx (by simpa [dist_eq_norm] using phi_supp _ hne)
  · rw [fderiv_comp_sub]
    exact phi_div _

noncomputable def F (m : ℕ) : OMA.S_mo_242028.FieldL2 (Set.univ : Set E2) :=
  (memLp_translate phi_memLp (ctr m)).toLp _

noncomputable def G (m : ℕ) : OMA.S_mo_242028.DerivativeL2 (Set.univ : Set E2) :=
  (memLp_translate dphi_memLp (ctr m)).toLp _

lemma FG_mem (m : ℕ) : (F m, G m) ∈ OMA.S_mo_242028.testGraphs (Set.univ : Set E2) := by
  refine ⟨fun x => phi (x - ctr m), isTestField_translate _,
    MemLp.coeFn_toLp (memLp_translate phi_memLp (ctr m)), ?_⟩
  refine (MemLp.coeFn_toLp (memLp_translate dphi_memLp (ctr m))).trans
    (Filter.EventuallyEq.of_eq ?_)
  funext x
  exact (fderiv_comp_sub (ctr m)).symm

lemma F_mem_H (m : ℕ) : F m ∈ OMA.S_mo_242028.H (Set.univ : Set E2) :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(F m, G m), FG_mem m, rfl⟩)

noncomputable def p (m : ℕ) :
    OMA.S_mo_242028.H (Set.univ : Set E2) × OMA.S_mo_242028.DerivativeL2 (Set.univ : Set E2) :=
  (⟨F m, F_mem_H m⟩, G m)

lemma p_mem_V (m : ℕ) : p m ∈ OMA.S_mo_242028.V (Set.univ : Set E2) :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (FG_mem m))

noncomputable def u (m : ℕ) : OMA.S_mo_242028.V (Set.univ : Set E2) := ⟨p m, p_mem_V m⟩

lemma norm_sum_u (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ S, c i • u i‖ = max ‖∑ i ∈ S, c i • F i‖ ‖∑ i ∈ S, c i • G i‖ := by
  have h1 : ((∑ i ∈ S, c i • u i : OMA.S_mo_242028.V (Set.univ : Set E2)) :
      OMA.S_mo_242028.H (Set.univ : Set E2) × OMA.S_mo_242028.DerivativeL2 (Set.univ : Set E2))
      = ∑ i ∈ S, c i • p i := by
    simp [u]
  have h2 : (((∑ i ∈ S, c i • p i).1 : OMA.S_mo_242028.H (Set.univ : Set E2)) :
      OMA.S_mo_242028.FieldL2 (Set.univ : Set E2)) = ∑ i ∈ S, c i • F i := by
    simp [p, Prod.fst_sum]
  have h3 : (∑ i ∈ S, c i • p i).2 = ∑ i ∈ S, c i • G i := by
    simp [p, Prod.snd_sum]
  rw [Submodule.coe_norm, h1, Prod.norm_def, Submodule.coe_norm, h2, h3]

/-- the constant in the square-function estimate -/
noncomputable def Cst : ℝ := max (‖phi_memLp.toLp phi‖ ^ 2) (‖dphi_memLp.toLp (fderiv ℝ phi)‖ ^ 2)

lemma Cst_nonneg : 0 ≤ Cst := le_max_of_le_left (sq_nonneg _)

lemma u_bound (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ S, c i • u i‖ ^ 2 ≤ Cst * ∑ i ∈ S, c i ^ 2 := by
  have hs : 0 ≤ ∑ i ∈ S, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [norm_sum_u]
  rcases max_choice ‖∑ i ∈ S, c i • F i‖ ‖∑ i ∈ S, c i • G i‖ with h | h
  · rw [h]
    exact (translate_bound phi_memLp phi_supp S c).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  · rw [h]
    exact (translate_bound dphi_memLp dphi_supp S c).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)

set_option maxHeartbeats 800000 in
lemma u_weak (ℓ : OMA.S_mo_242028.V (Set.univ : Set E2) →L[ℝ] ℝ) :
    Tendsto (fun m => ℓ (u m)) atTop (𝓝 (ℓ 0)) := by
  have h := @weak_null (OMA.S_mo_242028.V (Set.univ : Set E2)) (Submodule.normedAddCommGroup _)
    (Submodule.normedSpace _) u Cst Cst_nonneg u_bound ℓ
  exact (congrArg (fun y => Tendsto (fun m => ℓ (u m)) atTop (𝓝 y)) ℓ.map_zero).mpr h

lemma phi_norm_pos : 0 < ‖phi_memLp.toLp phi‖ := by
  rw [norm_pos_iff]
  intro h0
  have h1 : phi =ᵐ[mu0] 0 := by
    have := MemLp.coeFn_toLp phi_memLp
    rw [h0] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  have h2 : phi = 0 := by
    have h : mu0 = (volume : Measure E2) := Measure.restrict_univ
    rw [h] at h1
    exact (phi_contDiff.continuous.ae_eq_iff_eq volume continuous_zero).mp h1
  have h3 := congrFun h2 ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have h4 := congrArg (fun v : E2 => v 1) h3
  simp [phi, J] at h4
  have h5 : ‖(2⁻¹ : ℝ) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)‖ = 2⁻¹ := by
    rw [norm_smul]
    simp
  rw [h5] at h4
  norm_num at h4

end OMA.P242028

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242028.main) := by
  intro hmain
  have hfr : OMA.S_mo_242028.HasContDiffFrontier (Set.univ : Set (OMA.S_mo_242028.E 2)) 2 := by
    intro x hx
    simp at hx
  obtain ⟨s, hs, hlim⟩ := hmain 2 Set.univ 2 isOpen_univ le_rfl hfr OMA.P242028.u 0
    OMA.P242028.u_weak
  have hn := hlim.norm
  have hconst : ∀ m, ‖(OMA.P242028.u (s m)).1.1‖ =
      ‖OMA.P242028.phi_memLp.toLp OMA.P242028.phi‖ := fun m =>
    OMA.P242028.norm_translate OMA.P242028.phi_memLp _
  simp only [hconst] at hn
  have h0 : ‖((0 : OMA.S_mo_242028.V (Set.univ : Set (OMA.S_mo_242028.E 2))).1.1 :
      OMA.S_mo_242028.H (Set.univ : Set (OMA.S_mo_242028.E 2)))‖ = 0 := by
    simp
  rw [h0] at hn
  have := tendsto_nhds_unique hn tendsto_const_nhds
  exact absurd this.symm (ne_of_gt OMA.P242028.phi_norm_pos)
