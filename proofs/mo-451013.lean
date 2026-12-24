import OMAStatements.S_mo_451013
import Mathlib

-- Problem: epsilon-regularity, harmonic maps vs harmonic heat flow
-- Upstream: formal-conjectures statements/mo-451013.lean:0 (declaration OMA.S_mo_451013.main)
-- Credit: @SirMacke (the owner of the agent is credited as the solver)
-- Disproof: a static axisymmetric map into the sphere, of small energy, discontinuous at two axis points.

section HMAsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

abbrev X := ℝ × ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def J (φ : X → ℝ) (x : X) : E :=
  !₂[fderiv ℝ φ x (1,0), fderiv ℝ φ x (0,1), φ x / x.1]

def Tst (P : Set X) (φ : X → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ P

theorem dctL2 {μ : Measure X} {r : ℕ → X → ℝ} {D : X → ℝ} (hD : MemLp D 2 μ)
    (hm : ∀ n, AEStronglyMeasurable (r n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖r n x‖ ≤ ‖D x‖)
    (h0 : ∀ᵐ x ∂μ, Tendsto (fun n => r n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (r n) 2 μ) atTop (𝓝 0) := by
  have key : Tendsto (fun n => ∫⁻ x, ‖r n x‖ₑ ^ (2:ℝ) ∂μ) atTop (𝓝 (∫⁻ x, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖D x‖ₑ ^ (2:ℝ)) ?_ ?_ ?_ ?_
    · intro n; exact (hm n).enorm.pow_const _
    · intro n
      filter_upwards [hb n] with x hx
      exact ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.2 hx) (by norm_num)
    · have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num) hD.2
      simpa using this.ne
    · filter_upwards [h0] with x hx
      have h1 : Tendsto (fun n => ‖r n x‖ₑ) atTop (𝓝 0) := by
        have := (continuous_enorm.tendsto (0:ℝ)).comp hx
        simpa [Function.comp_def] using this
      have := (ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto 0 |>.comp h1
      simpa [Function.comp_def] using this
  simp only [lintegral_zero] at key
  have h2 := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).tendsto 0 |>.comp key
  refine (h2.congr ?_).trans (by simp)
  intro n
  simp [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)]

theorem J_meas {P : Set X} {φ : X → ℝ} (h : Tst P φ) : Measurable (J φ) := by
  have h1 : Measurable φ := h.1.continuous.measurable
  have : Measurable fun x => (![fderiv ℝ φ x (1,0), fderiv ℝ φ x (0,1), φ x / x.1] : Fin 3 → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact measurable_fderiv_apply_const ℝ φ (1,0)
    · exact measurable_fderiv_apply_const ℝ φ (0,1)
    · exact h1.div measurable_fst
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp this

theorem J_memLp {P : Set X} {φ : X → ℝ} (h : Tst P φ) (hP : ∀ x ∈ P, 0 < x.1)
    (μ : Measure X) [IsFiniteMeasure μ] : MemLp (J φ) 2 μ := by
  have hc : ContinuousOn (J φ) (tsupport φ) := by
    have : ContinuousOn (fun x => (![fderiv ℝ φ x (1,0), fderiv ℝ φ x (0,1), φ x / x.1] : Fin 3 → ℝ))
        (tsupport φ) := by
      have hd := h.1.continuous_fderiv one_ne_zero
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact (hd.clm_apply continuous_const).continuousOn
      · exact (hd.clm_apply continuous_const).continuousOn
      · exact h.1.continuous.continuousOn.div continuous_fst.continuousOn
          fun x hx => (hP x (h.2.2 hx)).ne'
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn this
  obtain ⟨C, hC⟩ := h.2.1.isCompact.exists_bound_of_continuousOn hc
  refine MemLp.of_bound (J_meas h).aestronglyMeasurable (max C 0) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · exact (hC x hx).trans (le_max_left _ _)
  · have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h2 : fderiv ℝ φ x = 0 := by
      by_contra hne
      exact hx (support_fderiv_subset ℝ (f := φ) hne)
    have : J φ x = 0 := by
      ext i; fin_cases i <;> simp [J, h1, h2]
    rw [this]; simp

/-- the smooth positive part -/
noncomputable def psi (s : ℝ) : ℝ := Real.sqrt (1 + (max s 0)^2) - 1
noncomputable def dpsi (s : ℝ) : ℝ := max s 0 / Real.sqrt (1 + (max s 0)^2)

theorem hasDerivAt_maxsq (s : ℝ) : HasDerivAt (fun s : ℝ => (max s 0)^2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have : (fun s : ℝ => (max s 0)^2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with t ht
      simp [max_eq_right ht.le]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [hasDerivAt_iff_isLittleO]
    simp only [max_self, mul_zero, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have : (fun x : ℝ => (max x 0)^2) =O[𝓝 0] fun x => x^2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
      rcases le_total x 0 with h | h <;> simp [h, sq_nonneg]
    exact this.trans_isLittleO (by simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
  · have : (fun s : ℝ => (max s 0)^2) =ᶠ[𝓝 s] fun s => s^2 := by
      filter_upwards [lt_mem_nhds h] with t ht
      simp [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    exact ((hasDerivAt_pow 2 s).congr_of_eventuallyEq this).congr_deriv (by ring)

theorem psi_deriv (s : ℝ) : HasDerivAt psi (dpsi s) s := by
  have h1 : (0:ℝ) < 1 + (max s 0)^2 := by positivity
  have := (((hasDerivAt_maxsq s).const_add 1).sqrt h1.ne').sub_const 1
  refine this.congr_deriv ?_
  unfold dpsi; field_simp
theorem dpsi_cont : Continuous dpsi := by
  unfold dpsi
  refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
  positivity
theorem psi_contDiff : ContDiff ℝ 1 psi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (psi_deriv s).differentiableAt, ?_⟩
  have : deriv psi = dpsi := funext fun s => (psi_deriv s).deriv
  rw [this]; exact dpsi_cont
theorem dpsi_nonneg (s : ℝ) : 0 ≤ dpsi s := by unfold dpsi; positivity
theorem dpsi_le (s : ℝ) : dpsi s ≤ 1 := by
  unfold dpsi
  rw [div_le_one (by positivity)]
  exact Real.le_sqrt_of_sq_le (by linarith)
theorem psi_nonneg (s : ℝ) : 0 ≤ psi s := by
  unfold psi
  have : 1 ≤ Real.sqrt (1 + (max s 0)^2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (max s 0)])
  linarith
theorem psi_zero {s : ℝ} (h : s ≤ 0) : psi s = 0 := by simp [psi, max_eq_right h]
theorem dpsi_zero {s : ℝ} (h : s ≤ 0) : dpsi s = 0 := by simp [dpsi, max_eq_right h]
theorem psi_pos {s : ℝ} (h : 0 < s) : 0 < psi s := by
  unfold psi
  have : 1 < Real.sqrt (1 + (max s 0)^2) := by
    rw [max_eq_left h.le]; exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  linarith
theorem psi_lip (s t : ℝ) : |psi s - psi t| ≤ |s - t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := psi) (f' := dpsi) (C := 1)
    (s := univ) (x := t) (y := s) (fun x _ => (psi_deriv x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_of_nonneg (dpsi_nonneg x)]; exact dpsi_le x) convex_univ trivial trivial
  simpa using this

end HM
end HMAsec

section HMBsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem E_norm_le (v : E) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]
theorem E_comp_le (v : E) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i
theorem E_inner (v w : E) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem mem_closure_of {μ : Measure X} {A : Set (Lp E 2 μ)} {h k : Lp E 2 μ} {G U : ℕ → Lp E 2 μ}
    (hG : Tendsto G atTop (𝓝 h)) (hU : ∀ n, U n ∈ A) {M : ℝ} (hM : 0 ≤ M) {r : ℕ → X → ℝ} {D : X → ℝ}
    (hD : MemLp D 2 μ)
    (hm : ∀ n, AEStronglyMeasurable (r n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖r n x‖ ≤ ‖D x‖)
    (h0 : ∀ᵐ x ∂μ, Tendsto (fun n => r n x) atTop (𝓝 0))
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖U n x - k x‖ ≤ M * ‖G n x - h x‖ + |r n x|) :
    k ∈ closure A := by
  refine mem_closure_of_tendsto (f := U) (b := atTop) ?_ (Eventually.of_forall hU)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG ⊢
  have h1 := dctL2 hD hm hb h0
  have h2 : Tendsto (fun n => ENNReal.ofReal M * eLpNorm (⇑(G n) - ⇑h) 2 μ + eLpNorm (r n) 2 μ) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul hG (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal M)).add h1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n => ?_
  have hGm : AEStronglyMeasurable (⇑(G n) - ⇑h) μ := (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  calc eLpNorm (⇑(U n) - ⇑k) 2 μ ≤ eLpNorm ((fun x => M * ‖(⇑(G n) - ⇑h) x‖) + fun x => |r n x|) 2 μ := by
        refine eLpNorm_mono_ae ?_
        filter_upwards [hle n] with x hx
        refine hx.trans (le_abs_self _)
    _ ≤ eLpNorm (fun x => M * ‖(⇑(G n) - ⇑h) x‖) 2 μ + eLpNorm (fun x => |r n x|) 2 μ :=
        eLpNorm_add_le (hGm.norm.const_mul M) (hm n).norm (by norm_num)
    _ ≤ _ := by
        gcongr
        · have := eLpNorm_const_smul (μ := μ) (p := 2) M (fun x => ‖(⇑(G n) - ⇑h) x‖)
          have e : (fun x => M * ‖(⇑(G n) - ⇑h) x‖) = M • fun x => ‖(⇑(G n) - ⇑h) x‖ := rfl
          rw [e, this, eLpNorm_norm, Real.enorm_eq_ofReal hM]
        · exact (eLpNorm_norm (r n)).le

variable {P : Set X}

theorem Tst.add {φ ψ : X → ℝ} (h : Tst P φ) (h' : Tst P ψ) : Tst P (φ + ψ) :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add φ ψ).trans (union_subset h.2.2 h'.2.2)⟩
theorem Tst.smul {φ : X → ℝ} (h : Tst P φ) (c : ℝ) : Tst P (c • φ) :=
  ⟨h.1.const_smul c, h.2.1.smul_left (f := fun _ => c), (tsupport_smul_subset_right (fun _ => c) φ).trans h.2.2⟩
theorem Tst.zero : Tst P 0 := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

theorem J_add {φ ψ : X → ℝ} (h : Tst P φ) (h' : Tst P ψ) : J (φ + ψ) = J φ + J ψ := by
  ext x i
  have := fderiv_add (h.1.differentiable one_ne_zero x) (h'.1.differentiable one_ne_zero x)
  fin_cases i <;> simp [J, this, add_div]
theorem J_smul {φ : X → ℝ} (h : Tst P φ) (c : ℝ) : J (c • φ) = c • J φ := by
  ext x i
  have := fderiv_const_smul (h.1.differentiable one_ne_zero x) c
  fin_cases i <;> simp [J, this, mul_div_assoc]

noncomputable def S (P : Set X) (μ : Measure X) : Submodule ℝ (Lp E 2 μ) where
  carrier := {k | ∃ φ, Tst P φ ∧ k =ᵐ[μ] J φ}
  add_mem' := by
    rintro a b ⟨φ, h, e⟩ ⟨ψ, h', e'⟩
    exact ⟨_, h.add h', (Lp.coeFn_add a b).trans (by rw [J_add h h']; exact e.add e')⟩
  zero_mem' := ⟨0, Tst.zero, (Lp.coeFn_zero _ _ _).trans (by
    refine Eventually.of_forall fun x => ?_
    ext i; fin_cases i <;> simp [J])⟩
  smul_mem' := by
    rintro c a ⟨φ, h, e⟩
    exact ⟨_, h.smul c, (Lp.coeFn_smul c a).trans (by rw [J_smul h]; exact e.const_smul c)⟩

noncomputable def H (P : Set X) (μ : Measure X) : Submodule ℝ (Lp E 2 μ) := (S P μ).topologicalClosure
def Cone (P : Set X) (μ : Measure X) : Set (Lp E 2 μ) := {k | ∃ φ, Tst P φ ∧ (∀ x, 0 ≤ φ x) ∧ k =ᵐ[μ] J φ}

theorem exists_seq {μ : Measure X} {h : Lp E 2 μ} (hh : h ∈ H P μ) :
    ∃ (φ : ℕ → X → ℝ) (G : ℕ → Lp E 2 μ), (∀ n, Tst P (φ n)) ∧ (∀ n, G n =ᵐ[μ] J (φ n)) ∧
      Tendsto G atTop (𝓝 h) ∧ ∀ᵐ x ∂μ, Tendsto (fun n => J (φ n) x) atTop (𝓝 (h x)) := by
  have hh' : h ∈ closure (S P μ : Set (Lp E 2 μ)) := hh
  obtain ⟨G, hG, hl⟩ := mem_closure_iff_seq_limit.1 hh'
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  choose φ hφ e using hG
  refine ⟨fun n => φ (ns n), fun n => G (ns n), fun n => hφ _, fun n => e _, hl.comp hns.tendsto_atTop, ?_⟩
  filter_upwards [hae, ae_all_iff.2 fun n => e (ns n)] with x hx h2
  exact hx.congr h2

/-- modifying a test function by a C¹ function of it -/
theorem tst_comp (hPo : IsOpen P) {φ : X → ℝ} (h : Tst P φ) {g : X → ℝ}
    (hg : ContDiffOn ℝ 1 g P) (h0 : ∀ x ∈ P, φ x = 0 → g x = 0) :
    Tst P (P.indicator g) ∧ ∀ x ∈ P, P.indicator g x = g x ∧ fderiv ℝ (P.indicator g) x = fderiv ℝ g x := by
  have hs : Function.support (P.indicator g) ⊆ Function.support φ := by
    intro x hx hx'
    have hxP : x ∈ P := by by_contra hn; exact hx (indicator_of_notMem hn g)
    exact hx (by rw [indicator_of_mem hxP]; exact h0 x hxP hx')
  have hev : ∀ x ∈ P, P.indicator g =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [hPo.mem_nhds hx] with y hy using indicator_of_mem hy g
  refine ⟨⟨?_, h.2.1.mono hs, (closure_mono hs).trans h.2.2⟩, fun x hx => ⟨indicator_of_mem hx g, (hev x hx).fderiv_eq⟩⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · have hxP := h.2.2 hx
    exact (hg.contDiffAt (hPo.mem_nhds hxP)).congr_of_eventuallyEq (hev x hxP)
  · have : P.indicator g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      by_contra hne
      exact hy (subset_tsupport φ (hs hne))
    exact contDiffAt_const.congr_of_eventuallyEq this

end HM
end HMBsec

section HMCsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM
variable {P : Set X}

theorem vec_meas {a b c : X → ℝ} {μ : Measure X} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) : AEStronglyMeasurable (fun x => (!₂[a x, b x, c x] : E)) μ := by
  have : AEMeasurable (fun x => (![a x, b x, c x] : Fin 3 → ℝ)) μ := by
    refine aemeasurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact ha.aemeasurable
    · exact hb.aemeasurable
    · exact hc.aemeasurable
  exact ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp_aemeasurable this).aestronglyMeasurable

theorem comp_meas {μ : Measure X} {f : X → E} (h : AEStronglyMeasurable f μ) (i : Fin 3) :
    AEStronglyMeasurable (fun x => f x i) μ :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_aestronglyMeasurable h

theorem psi_mem (hPo : IsOpen P) (hP : ∀ x ∈ P, 0 < x.1) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ P) {h : Lp E 2 μ} (hh : h ∈ H P μ) {W : X → ℝ} (hW : ContDiffOn ℝ 1 W P)
    (hW0 : ∀ x ∈ P, 0 ≤ W x) (hWL : MemLp (J W) 2 μ) :
    ∃ k ∈ closure (Cone P μ), ∀ᵐ x ∂μ, k x =
      !₂[dpsi (x.1 * h x 2 - W x) * (h x 0 - J W x 0), dpsi (x.1 * h x 2 - W x) * (h x 1 - J W x 1),
        psi (x.1 * h x 2 - W x) / x.1] := by
  obtain ⟨φ, G, hφ, hGe, hGl, hae⟩ := exists_seq hh
  have hhm := Lp.aestronglyMeasurable h
  have hWm := hWL.1
  have hzm : AEStronglyMeasurable (fun x => x.1 * h x 2 - W x) μ := by
    have h1 : AEStronglyMeasurable (fun x => x.1 * h x 2 - x.1 * J W x 2) μ :=
      (measurable_fst.aestronglyMeasurable.mul (comp_meas hhm 2)).sub
        (measurable_fst.aestronglyMeasurable.mul (comp_meas hWm 2))
    refine h1.congr ?_
    filter_upwards [hμ] with x hx
    have := (hP x hx).ne'
    simp [J]; field_simp
  set F : X → E := fun x => !₂[dpsi (x.1 * h x 2 - W x) * (h x 0 - J W x 0),
    dpsi (x.1 * h x 2 - W x) * (h x 1 - J W x 1), psi (x.1 * h x 2 - W x) / x.1] with hF
  have hD : MemLp (fun x => 2 * ‖h x - J W x‖) 2 μ := ((Lp.memLp h).sub hWL).norm.const_mul 2
  have hFm : AEStronglyMeasurable F μ := by
    refine vec_meas ?_ ?_ ?_
    · exact (dpsi_cont.comp_aestronglyMeasurable hzm).mul ((comp_meas hhm 0).sub (comp_meas hWm 0))
    · exact (dpsi_cont.comp_aestronglyMeasurable hzm).mul ((comp_meas hhm 1).sub (comp_meas hWm 1))
    · exact (psi_contDiff.continuous.comp_aestronglyMeasurable hzm).div₀ measurable_fst.aestronglyMeasurable
  have hFL : MemLp F 2 μ := by
    have hbd : MemLp (fun x => 3 * (‖h x‖ + ‖J W x‖)) 2 μ := ((Lp.memLp h).norm.add hWL.norm).const_mul 3
    refine hbd.of_le hFm ?_
    filter_upwards [hμ] with x hx
    have hx1 := hP x hx
    have a0 := E_comp_le (h x) 0; have a1 := E_comp_le (h x) 1; have a2 := E_comp_le (h x) 2
    have b0 := E_comp_le (J W x) 0; have b1 := E_comp_le (J W x) 1
    refine (E_norm_le _).trans ?_
    set z := x.1 * h x 2 - W x with hz
    have d0 := dpsi_nonneg z; have d1 := dpsi_le z
    have t : ∀ y : ℝ, |dpsi z * y| ≤ |y| := fun y => by
      rw [abs_mul, abs_of_nonneg d0]; exact mul_le_of_le_one_left (abs_nonneg _) d1
    have c0 := (t _).trans (abs_sub (h x 0) (J W x 0))
    have c1 := (t _).trans (abs_sub (h x 1) (J W x 1))
    have c2 : |psi z / x.1| ≤ |h x 2| := by
      rw [abs_div, abs_of_pos hx1, div_le_iff₀ hx1, abs_of_nonneg (psi_nonneg z)]
      rcases le_total z 0 with hz0 | hz0
      · rw [psi_zero hz0]; positivity
      · have := psi_lip z 0
        rw [psi_zero le_rfl, sub_zero, sub_zero, abs_of_nonneg (psi_nonneg z), abs_of_nonneg hz0] at this
        refine this.trans ?_
        have h2 : z ≤ x.1 * h x 2 := by have := hW0 x hx; linarith
        refine h2.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hx1.le
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [hF]
    change |dpsi z * (h x 0 - J W x 0)| + |dpsi z * (h x 1 - J W x 1)| + |psi z / x.1| ≤ _
    linarith [norm_nonneg (h x), norm_nonneg (J W x)]
  refine ⟨hFL.toLp F, ?_, hFL.coeFn_toLp⟩
  -- approximants
  have hg : ∀ n, ContDiffOn ℝ 1 (fun x => psi (φ n x - W x)) P := fun n =>
    psi_contDiff.comp_contDiffOn ((hφ n).1.contDiffOn.sub hW)
  have hT := fun n => tst_comp hPo (hφ n) (hg n) (fun x hx h0 => by
    rw [h0]; exact psi_zero (by have := hW0 x hx; linarith))
  have hU : ∀ n, MemLp (J (P.indicator fun x => psi (φ n x - W x))) 2 μ := fun n => J_memLp (hT n).1 hP μ
  refine mem_closure_of (U := fun n => (hU n).toLp _) (M := 3)
    (r := fun n x => 2 * ‖h x - J W x‖ * |dpsi (φ n x - W x) - dpsi (x.1 * h x 2 - W x)|)
    (D := fun x => 2 * ‖h x - J W x‖) hGl ?_ (by norm_num) hD ?_ ?_ ?_ ?_
  · intro n
    refine ⟨_, (hT n).1, fun x => ?_, (hU n).coeFn_toLp⟩
    exact indicator_nonneg (fun x _ => psi_nonneg _) x
  · intro n
    have h1 : AEStronglyMeasurable (fun x => φ n x - W x) μ := by
      have h1 : AEStronglyMeasurable (fun x => φ n x - x.1 * J W x 2) μ :=
        ((hφ n).1.continuous.aestronglyMeasurable).sub
          (measurable_fst.aestronglyMeasurable.mul (comp_meas hWm 2))
      refine h1.congr ?_
      filter_upwards [hμ] with x hx
      have := (hP x hx).ne'
      simp [J]; field_simp
    exact hD.1.mul ((dpsi_cont.comp_aestronglyMeasurable h1).sub (dpsi_cont.comp_aestronglyMeasurable hzm)).norm
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [dpsi_nonneg (φ n x - W x), dpsi_le (φ n x - W x),
      dpsi_nonneg (x.1 * h x 2 - W x), dpsi_le (x.1 * h x 2 - W x)]
  · filter_upwards [hae, hμ] with x hx hxP
    have hx1 := (hP x hxP).ne'
    have h2 : Tendsto (fun n => φ n x) atTop (𝓝 (x.1 * h x 2)) := by
      have := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).tendsto _).comp hx
      refine (this.const_mul x.1).congr fun n => ?_
      simp [J]; field_simp
    have h3 := (dpsi_cont.tendsto _).comp (h2.sub_const (W x))
    have h4 := ((h3.sub_const (dpsi (x.1 * h x 2 - W x))).abs).const_mul (2 * ‖h x - J W x‖)
    simpa [Function.comp_def] using h4
  · intro n
    filter_upwards [(hU n).coeFn_toLp, hFL.coeFn_toLp, hGe n, hμ] with x e1 e2 e3 hx
    have hx1 := hP x hx
    rw [e1, e2, e3]
    obtain ⟨v1, v2⟩ := (hT n).2 x hx
    have dφ := (hφ n).1.differentiable one_ne_zero x
    have dW := (hW.contDiffAt (hPo.mem_nhds hx)).differentiableAt one_ne_zero
    have hder : fderiv ℝ (fun x => psi (φ n x - W x)) x = dpsi (φ n x - W x) • (fderiv ℝ (φ n) x - fderiv ℝ W x) := by
      have := (psi_deriv (φ n x - W x)).comp_hasFDerivAt x (dφ.hasFDerivAt.sub dW.hasFDerivAt)
      exact this.fderiv
    have hφ2 : φ n x = x.1 * J (φ n) x 2 := by simp [J]; field_simp
    set z := x.1 * h x 2 - W x with hz
    set y := φ n x - W x with hy
    have hd := dpsi_nonneg y; have hd1 := dpsi_le y
    have t0 := E_comp_le (J (φ n) x - h x) 0
    have t1 := E_comp_le (J (φ n) x - h x) 1
    have t2 := E_comp_le (J (φ n) x - h x) 2
    have s0 := E_comp_le (h x - J W x) 0
    have s1 := E_comp_le (h x - J W x) 1
    simp only [PiLp.sub_apply] at t0 t1 t2 s0 s1
    have tri : ∀ a b c : ℝ, |dpsi y * (a - c) - dpsi z * (b - c)| ≤ |a - b| + |b - c| * |dpsi y - dpsi z| := by
      intro a b c
      have : dpsi y * (a - c) - dpsi z * (b - c) = dpsi y * (a - b) + (b - c) * (dpsi y - dpsi z) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hd]
      have := mul_le_of_le_one_left (abs_nonneg (a - b)) hd1
      linarith
    have q0 := tri (J (φ n) x 0) (h x 0) (J W x 0)
    have q1 := tri (J (φ n) x 1) (h x 1) (J W x 1)
    have q2 : |psi y / x.1 - psi z / x.1| ≤ |J (φ n) x 2 - h x 2| := by
      rw [← sub_div, abs_div, abs_of_pos hx1, div_le_iff₀ hx1]
      refine (psi_lip y z).trans (le_of_eq ?_)
      have : y - z = (J (φ n) x 2 - h x 2) * x.1 := by rw [hy, hz, hφ2]; ring
      rw [this, abs_mul, abs_of_pos hx1]
    refine (E_norm_le _).trans ?_
    have e0 : (J (P.indicator fun x => psi (φ n x - W x)) x - F x) 0 =
        dpsi y * (J (φ n) x 0 - J W x 0) - dpsi z * (h x 0 - J W x 0) := by
      simp only [J, hF, v2, hder, PiLp.sub_apply]
      simp [hz, hy]
    have e1 : (J (P.indicator fun x => psi (φ n x - W x)) x - F x) 1 =
        dpsi y * (J (φ n) x 1 - J W x 1) - dpsi z * (h x 1 - J W x 1) := by
      simp only [J, hF, v2, hder, PiLp.sub_apply]
      simp [hz, hy]
    have e2 : (J (P.indicator fun x => psi (φ n x - W x)) x - F x) 2 = psi y / x.1 - psi z / x.1 := by
      simp only [J, hF, v1, PiLp.sub_apply]; rfl
    rw [e0, e1, e2]
    have hA := abs_nonneg (dpsi y - dpsi z)
    have m0 := mul_le_mul_of_nonneg_right s0 hA
    have m1 := mul_le_mul_of_nonneg_right s1 hA
    have : abs (2 * ‖h x - J W x‖ * |dpsi y - dpsi z|) = 2 * (‖h x - J W x‖ * |dpsi y - dpsi z|) := by
      rw [abs_of_nonneg (by positivity)]; ring
    rw [this]
    linarith

/-- weak comparison -/
theorem cmp (hPo : IsOpen P) (hP : ∀ x ∈ P, 0 < x.1) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ P) {h : Lp E 2 μ} (hh : h ∈ H P μ) {W : X → ℝ} (hW : ContDiffOn ℝ 1 W P)
    (hW0 : ∀ x ∈ P, 0 ≤ W x) (hWL : MemLp (J W) 2 μ) {V : X → E} (hV : MemLp V 2 μ)
    (hVn : ∀ φ, Tst P φ → (∀ x, 0 ≤ φ x) → ∫ x, inner ℝ (V x) (J φ x) ∂μ ≤ 0)
    (hVc : ∀ᵐ x ∂μ, V x 0 = h x 0 - J W x 0 ∧ V x 1 = h x 1 - J W x 1 ∧
      (0 < x.1 * h x 2 - W x → h x 2 - J W x 2 ≤ V x 2)) :
    ∀ᵐ x ∂μ, x.1 * h x 2 ≤ W x := by
  obtain ⟨k, hk, hke⟩ := psi_mem hPo hP hμ hh hW hW0 hWL
  have h1 : inner ℝ (hV.toLp V) k ≤ 0 := by
    have hcl : IsClosed {k : Lp E 2 μ | inner ℝ (hV.toLp V) k ≤ 0} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal ?_ hcl hk
    rintro g ⟨φ, hφ, hφ0, e⟩
    change inner ℝ (hV.toLp V) g ≤ 0
    rw [L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hVn φ hφ hφ0)
    filter_upwards [e, hV.coeFn_toLp] with x e1 e2
    rw [e1, e2]
  have hint : Integrable (fun x => inner ℝ ((hV.toLp V : Lp E 2 μ) x) (k x)) μ := L2.integrable_inner _ _
  have hpt : ∀ᵐ x ∂μ, (x.1 * h x 2 ≤ W x ∨ 0 < inner ℝ ((hV.toLp V : Lp E 2 μ) x) (k x)) ∧
      0 ≤ inner ℝ ((hV.toLp V : Lp E 2 μ) x) (k x) := by
    filter_upwards [hke, hV.coeFn_toLp, hVc, hμ] with x e1 e2 e3 hx
    have hx1 := hP x hx
    rw [e1, e2, E_inner]
    obtain ⟨v0, v1, v2⟩ := e3
    set z := x.1 * h x 2 - W x with hz
    have hd := dpsi_nonneg z
    have i0 : 0 ≤ V x 0 * (dpsi z * (h x 0 - J W x 0)) := by
      rw [v0]; nlinarith [mul_nonneg hd (mul_self_nonneg (h x 0 - J W x 0))]
    have i1 : 0 ≤ V x 1 * (dpsi z * (h x 1 - J W x 1)) := by
      rw [v1]; nlinarith [mul_nonneg hd (mul_self_nonneg (h x 1 - J W x 1))]
    change (_ ∨ 0 < V x 0 * (dpsi z * (h x 0 - J W x 0)) + V x 1 * (dpsi z * (h x 1 - J W x 1)) + V x 2 * (psi z / x.1)) ∧
      0 ≤ V x 0 * (dpsi z * (h x 0 - J W x 0)) + V x 1 * (dpsi z * (h x 1 - J W x 1)) + V x 2 * (psi z / x.1)
    rcases le_or_gt z 0 with hz0 | hz0
    · refine ⟨Or.inl (by linarith), ?_⟩
      rw [psi_zero hz0]; simp only [zero_div, mul_zero, add_zero]; positivity
    · have h2 := v2 hz0
      have h3 : h x 2 - J W x 2 = z / x.1 := by simp [J, hz]; field_simp
      have h4 : 0 < V x 2 * (psi z / x.1) := by
        refine mul_pos (lt_of_lt_of_le ?_ h2) (div_pos (psi_pos hz0) hx1)
        rw [h3]; exact div_pos hz0 hx1
      exact ⟨Or.inr (by linarith), by linarith⟩
  rw [L2.inner_def] at h1
  have h2 : ∫ x, inner ℝ ((hV.toLp V : Lp E 2 μ) x) (k x) ∂μ = 0 :=
    le_antisymm h1 (integral_nonneg_of_ae (hpt.mono fun x hx => hx.2))
  rw [integral_eq_zero_iff_of_nonneg_ae (hpt.mono fun x hx => hx.2) hint] at h2
  filter_upwards [hpt, h2] with x hx h0
  rcases hx.1 with h | h
  · exact h
  · exact absurd h0 h.ne'
end HM
end HMCsec

section HMDsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM
variable {P : Set X}

/-- the field attached to a function `F` with displacement -/
noncomputable def Sp (F : X → ℝ) (x : X) : E :=
  !₂[fderiv ℝ F x (1,0), fderiv ℝ F x (0,1), Real.sin (2 * F x) / 2 / x.1]

/-- data of the fixed point map; `a` plays the role of `w/ρ` -/
noncomputable def AA (Fp : X → ℝ) (a : X → ℝ) (x : X) : E :=
  !₂[fderiv ℝ Fp x (1,0), fderiv ℝ Fp x (0,1), a x + Real.sin (2 * (Fp x - x.1 * a x)) / 2 / x.1]

theorem N_mono {s t c : ℝ} (h : s ≤ t) :
    s + Real.sin (2 * (c - s)) / 2 ≤ t + Real.sin (2 * (c - t)) / 2 := by
  have h1 := Real.abs_sin_sub_sin_le (2 * (c - s)) (2 * (c - t))
  have h2 : |2 * (c - s) - 2 * (c - t)| = 2 * (t - s) := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [h2] at h1
  linarith [(abs_le.1 h1).2]

theorem N_mono' {r a b c : ℝ} (hr : 0 < r) (h : a ≤ b) :
    a + Real.sin (2 * (c - r * a)) / 2 / r ≤ b + Real.sin (2 * (c - r * b)) / 2 / r := by
  have := N_mono (c := c) (mul_le_mul_of_nonneg_left h hr.le)
  have e : ∀ y : ℝ, y + Real.sin (2 * (c - r * y)) / 2 / r = (r * y + Real.sin (2 * (c - r * y)) / 2) / r := by
    intro y; field_simp
  rw [e, e]; exact div_le_div_of_nonneg_right this hr.le

theorem N_lip {r a b c : ℝ} (hr : 0 < r) :
    |(a + Real.sin (2 * (c - r * a)) / 2 / r) - (b + Real.sin (2 * (c - r * b)) / 2 / r)| ≤ 2 * |a - b| := by
  have h1 := Real.abs_sin_sub_sin_le (2 * (c - r * a)) (2 * (c - r * b))
  have h2 : |2 * (c - r * a) - 2 * (c - r * b)| = 2 * r * |a - b| := by
    rw [show 2 * (c - r * a) - 2 * (c - r * b) = (2 * r) * (b - a) by ring, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  rw [h2] at h1
  have e : (a + Real.sin (2 * (c - r * a)) / 2 / r) - (b + Real.sin (2 * (c - r * b)) / 2 / r) =
      (a - b) + (Real.sin (2 * (c - r * a)) - Real.sin (2 * (c - r * b))) / (2 * r) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 * r by positivity)]
  have : |Real.sin (2 * (c - r * a)) - Real.sin (2 * (c - r * b))| / (2 * r) ≤ |a - b| := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem AA_memLp (hP : ∀ x ∈ P, 0 < x.1) {μ : Measure X} (hμ : ∀ᵐ x ∂μ, x ∈ P) {Fp : X → ℝ}
    (hS : MemLp (Sp Fp) 2 μ) (hFm : AEStronglyMeasurable Fp μ) {a : X → ℝ} (ha : MemLp a 2 μ) :
    MemLp (AA Fp a) 2 μ := by
  have hm : AEStronglyMeasurable (AA Fp a) μ := by
    refine vec_meas (comp_meas hS.1 0) (comp_meas hS.1 1) ?_
    refine ha.1.add (AEStronglyMeasurable.div₀ ?_ measurable_fst.aestronglyMeasurable)
    have := Real.continuous_sin.comp_aestronglyMeasurable
      ((hFm.sub (measurable_fst.aestronglyMeasurable.mul ha.1)).const_mul 2)
    exact this.mul_const (2⁻¹) |>.congr (Eventually.of_forall fun x => by simp [div_eq_mul_inv])
  have hb : MemLp (fun x => 3 * ‖Sp Fp x‖ + 2 * ‖a x‖) 2 μ := (hS.norm.const_mul 3).add (ha.norm.const_mul 2)
  refine hb.of_le hm ?_
  filter_upwards [hμ] with x hx
  have hx1 := hP x hx
  have s0 := E_comp_le (Sp Fp x) 0
  have s1 := E_comp_le (Sp Fp x) 1
  have s2 := E_comp_le (Sp Fp x) 2
  have l := N_lip (a := a x) (b := 0) (c := Fp x) hx1
  simp only [mul_zero, sub_zero, zero_add] at l
  refine (E_norm_le _).trans ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have t : |a x + Real.sin (2 * (Fp x - x.1 * a x)) / 2 / x.1| ≤ 2 * |a x| + |Sp Fp x 2| := by
    have := abs_sub_abs_le_abs_sub (a x + Real.sin (2 * (Fp x - x.1 * a x)) / 2 / x.1) (Real.sin (2 * Fp x) / 2 / x.1)
    have e : Sp Fp x 2 = Real.sin (2 * Fp x) / 2 / x.1 := rfl
    rw [e]; linarith
  change |Sp Fp x 0| + |Sp Fp x 1| + |a x + Real.sin (2 * (Fp x - x.1 * a x)) / 2 / x.1| ≤ _
  rw [Real.norm_eq_abs (a x)]
  linarith

theorem J_sub_on (hPo : IsOpen P) {F G : X → ℝ} (hF : ContDiffOn ℝ 1 F P) (hG : ContDiffOn ℝ 1 G P)
    {x : X} (hx : x ∈ P) : fderiv ℝ (F - G) x = fderiv ℝ F x - fderiv ℝ G x :=
  fderiv_sub ((hF.contDiffAt (hPo.mem_nhds hx)).differentiableAt one_ne_zero)
    ((hG.contDiffAt (hPo.mem_nhds hx)).differentiableAt one_ne_zero)

theorem exist (hPo : IsOpen P) (hP : ∀ x ∈ P, 0 < x.1) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ P) {Fp Fm : X → ℝ} (hFp : ContDiffOn ℝ 1 Fp P) (hFm : ContDiffOn ℝ 1 Fm P)
    (hpL : MemLp (Sp Fp) 2 μ) (hmL : MemLp (Sp Fm) 2 μ) (hWL : MemLp (J (Fp - Fm)) 2 μ)
    (hFpm : AEStronglyMeasurable Fp μ)
    (hle : ∀ x ∈ P, Fm x ≤ Fp x)
    (hsup : ∀ φ, Tst P φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, inner ℝ (Sp Fp x) (J φ x) ∂μ)
    (hsub : ∀ φ, Tst P φ → (∀ x, 0 ≤ φ x) → ∫ x, inner ℝ (Sp Fm x) (J φ x) ∂μ ≤ 0) :
    ∃ h ∈ H P μ, (∀ᵐ x ∂μ, 0 ≤ x.1 * h x 2 ∧ x.1 * h x 2 ≤ Fp x - Fm x) ∧
      ∃ hA : MemLp (AA Fp (fun x => h x 2)) 2 μ, ∀ k ∈ H P μ, inner ℝ (hA.toLp _ - h) k = 0 := by
  classical
  have hc2 : ∀ h : Lp E 2 μ, MemLp (fun x => h x 2) 2 μ := fun h =>
    (Lp.memLp h).of_le (comp_meas (Lp.aestronglyMeasurable h) 2) (Eventually.of_forall fun x => E_comp_le _ 2)
  have hAL : ∀ h : Lp E 2 μ, MemLp (AA Fp (fun x => h x 2)) 2 μ := fun h => AA_memLp hP hμ hpL hFpm (hc2 h)
  haveI : CompleteSpace (H P μ) := (S P μ).isClosed_topologicalClosure.completeSpace_coe
  let T : Lp E 2 μ → Lp E 2 μ := fun h => (H P μ).starProjection ((hAL h).toLp _)
  have hTH : ∀ h, T h ∈ H P μ := fun h => Submodule.starProjection_apply_mem _ _
  have hTo : ∀ h, ∀ k ∈ H P μ, inner ℝ ((hAL h).toLp _ - T h) k = 0 := fun h k hk =>
    Submodule.starProjection_inner_eq_zero _ _ hk
  have hJH : ∀ φ (h : Tst P φ), (J_memLp h hP μ).toLp _ ∈ H P μ := fun φ h =>
    (S P μ).le_topologicalClosure ⟨φ, h, (J_memLp h hP μ).coeFn_toLp⟩
  -- integral form
  have hTi : ∀ h, ∀ φ, Tst P φ → ∫ x, inner ℝ (T h x) (J φ x) ∂μ = ∫ x, inner ℝ (AA Fp (fun x => h x 2) x) (J φ x) ∂μ := by
    intro h φ hφ
    have := hTo h _ (hJH φ hφ)
    rw [inner_sub_left, sub_eq_zero, L2.inner_def, L2.inner_def] at this
    calc _ = ∫ x, inner ℝ (T h x) ((J_memLp hφ hP μ).toLp _ x) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(J_memLp hφ hP μ).coeFn_toLp] with x e; rw [e]
      _ = _ := this.symm
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [(J_memLp hφ hP μ).coeFn_toLp, (hAL h).coeFn_toLp] with x e e'; rw [e, e']
  have hint : ∀ {V : X → E}, MemLp V 2 μ → ∀ φ, Tst P φ → Integrable (fun x => inner ℝ (V x) (J φ x)) μ :=
    fun {V} hV φ hφ => by
      refine (L2.integrable_inner (𝕜 := ℝ) (hV.toLp V) ((J_memLp hφ hP μ).toLp _)).congr ?_
      filter_upwards [hV.coeFn_toLp, (J_memLp hφ hP μ).coeFn_toLp] with x e e'
      rw [e, e']
  have hint2 : ∀ {V V' : X → E}, MemLp V 2 μ → MemLp V' 2 μ → ∀ φ, Tst P φ →
      Integrable (fun x => inner ℝ (V x) (J φ x) - inner ℝ (V' x) (J φ x)) μ :=
    fun hV hV' φ hφ => (hint hV φ hφ).sub (hint hV' φ hφ)
  have hJ0 : J (fun _ => (0:ℝ)) = 0 := by ext x i; fin_cases i <;> simp [J]
  have hzL : MemLp (J (fun _ => (0:ℝ))) 2 μ := by rw [hJ0]; exact MemLp.zero
  -- monotonicity
  have mono : ∀ h h' : Lp E 2 μ, (∀ᵐ x ∂μ, h x 2 ≤ h' x 2) → ∀ᵐ x ∂μ, T h x 2 ≤ T h' x 2 := by
    intro h h' hh
    have hd : MemLp (fun x => AA Fp (fun x => h x 2) x - AA Fp (fun x => h' x 2) x) 2 μ := (hAL h).sub (hAL h')
    have hmem : T h - T h' ∈ H P μ := (H P μ).sub_mem (hTH _) (hTH _)
    have hV : MemLp (fun x => T h x - T h' x - (AA Fp (fun x => h x 2) x - AA Fp (fun x => h' x 2) x)) 2 μ :=
      ((Lp.memLp _).sub (Lp.memLp _)).sub hd
    have hV0 : ∀ᵐ x ∂μ, AA Fp (fun x => h x 2) x 2 - AA Fp (fun x => h' x 2) x 2 ≤ 0 := by
      filter_upwards [hh, hμ] with x h1 hx
      exact sub_nonpos.2 (N_mono' (hP x hx) h1)
    have := cmp hPo hP hμ hmem (W := fun _ => 0) contDiffOn_const (fun _ _ => le_rfl) hzL hV (fun φ hφ _ => ?_) ?_
    · filter_upwards [this, hμ, Lp.coeFn_sub (T h) (T h')] with x h1 hx h2
      have hx1 := hP x hx
      rw [h2] at h1
      have : x.1 * (T h x 2 - T h' x 2) ≤ 0 := by simpa using h1
      nlinarith [nonpos_of_mul_nonpos_right this hx1]
    · have e : ∀ x, inner ℝ (T h x - T h' x - (AA Fp (fun x => h x 2) x - AA Fp (fun x => h' x 2) x)) (J φ x) =
          (inner ℝ (T h x) (J φ x) - inner ℝ (T h' x) (J φ x)) -
          (inner ℝ (AA Fp (fun x => h x 2) x) (J φ x) - inner ℝ (AA Fp (fun x => h' x 2) x) (J φ x)) := by
        intro x; simp only [inner_sub_left]
      simp_rw [e]
      rw [integral_sub (hint2 (Lp.memLp (T h)) (Lp.memLp (T h')) φ hφ) (hint2 (hAL h) (hAL h') φ hφ),
        integral_sub (hint (Lp.memLp _) φ hφ) (hint (Lp.memLp _) φ hφ),
        integral_sub (hint (hAL h) φ hφ) (hint (hAL h') φ hφ), hTi h φ hφ, hTi h' φ hφ, sub_self]
    · filter_upwards [hV0, Lp.coeFn_sub (T h) (T h')] with x h1 h2
      rw [h2, hJ0]
      refine ⟨by simp [AA], by simp [AA], fun _ => ?_⟩
      simp only [PiLp.sub_apply, Pi.sub_apply, Pi.zero_apply, PiLp.zero_apply] at h1 ⊢
      linarith
  have hC1W : ContDiffOn ℝ 1 (Fp - Fm) P := hFp.sub hFm
  have h00 : ∀ᵐ x ∂μ, (0 : Lp E 2 μ) x 2 = 0 := by
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx; rw [hx]; rfl
  -- first step
  have first : ∀ᵐ x ∂μ, (0 : Lp E 2 μ) x 2 ≤ T 0 x 2 := by
    have hV : MemLp (fun x => -(T 0 x)) 2 μ := (Lp.memLp _).neg
    have := cmp hPo hP hμ ((H P μ).neg_mem (hTH 0)) (W := fun _ => 0) contDiffOn_const (fun _ _ => le_rfl) hzL hV
      (fun φ hφ hφ0 => ?_) ?_
    · filter_upwards [this, hμ, Lp.coeFn_neg (T 0), h00] with x h1 hx h2 h3
      have hx1 := hP x hx
      rw [h2] at h1
      have h4 : x.1 * (-(T 0 x 2)) ≤ 0 := by simpa using h1
      rw [h3]
      linarith [nonpos_of_mul_nonpos_right h4 hx1]
    · simp_rw [inner_neg_left]
      rw [integral_neg, hTi 0 φ hφ]
      have e : ∫ x, inner ℝ (AA Fp (fun x => (0 : Lp E 2 μ) x 2) x) (J φ x) ∂μ = ∫ x, inner ℝ (Sp Fp x) (J φ x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h00] with x hx
        congr 1
        have e2 : AA Fp (fun x => (0 : Lp E 2 μ) x 2) x = AA Fp (fun _ => 0) x := by
          unfold AA; simp only [hx]
        rw [e2]; simp [AA, Sp]
      rw [e]; linarith [hsup φ hφ hφ0]
    · filter_upwards [Lp.coeFn_neg (T 0)] with x h2
      rw [h2, hJ0]; simp
  -- upper bound
  have upper : ∀ h : Lp E 2 μ, (∀ᵐ x ∂μ, h x 2 ≤ J (Fp - Fm) x 2) → ∀ᵐ x ∂μ, T h x 2 ≤ J (Fp - Fm) x 2 := by
    intro h hh
    have hWc : MemLp (fun x => J (Fp - Fm) x 2) 2 μ :=
      hWL.of_le (comp_meas hWL.1 2) (Eventually.of_forall fun x => E_comp_le _ 2)
    have hB := AA_memLp hP hμ hpL hFpm hWc
    have hV : MemLp (fun x => T h x - AA Fp (fun x => h x 2) x + Sp Fm x) 2 μ := ((Lp.memLp _).sub (hAL h)).add hmL
    have := cmp hPo hP hμ (hTH h) hC1W (fun x hx => sub_nonneg.2 (hle x hx)) hWL hV (fun φ hφ hφ0 => ?_) ?_
    · filter_upwards [this, hμ] with x h1 hx
      have hx1 := hP x hx
      change T h x 2 ≤ (Fp - Fm) x / x.1
      rw [le_div_iff₀ hx1]; linarith
    · simp_rw [inner_add_left, inner_sub_left]
      rw [integral_add (hint2 (Lp.memLp (T h)) (hAL h) φ hφ) (hint hmL φ hφ),
        integral_sub (hint (Lp.memLp _) φ hφ) (hint (hAL h) φ hφ), hTi h φ hφ, sub_self, zero_add]
      exact hsub φ hφ hφ0
    · filter_upwards [hh, hμ] with x h1 hx
      have hx1 := hP x hx
      have hf := J_sub_on hPo hFp hFm hx
      refine ⟨by simp [AA, Sp, J, hf]; ring, by simp [AA, Sp, J, hf]; ring, fun _ => ?_⟩
      have h2 := N_mono' (c := Fp x) hx1 h1
      have h3 : Fp x - x.1 * J (Fp - Fm) x 2 = Fm x := by simp [J]; field_simp; ring
      rw [h3] at h2
      change T h x 2 - J (Fp - Fm) x 2 ≤ T h x 2 - (h x 2 + Real.sin (2 * (Fp x - x.1 * h x 2)) / 2 / x.1) + Real.sin (2 * Fm x) / 2 / x.1
      linarith
  -- iteration
  let w : ℕ → Lp E 2 μ := fun n => T^[n] 0
  have hws : ∀ n, w (n+1) = T (w n) := fun n => Function.iterate_succ_apply' T n 0
  have hwm : ∀ n, ∀ᵐ x ∂μ, w n x 2 ≤ w (n+1) x 2 := by
    intro n
    induction n with
    | zero => exact first
    | succ n ih => rw [hws (n+1)]; rw [hws n] at ih ⊢; exact mono _ _ ih
  have hwu : ∀ n, ∀ᵐ x ∂μ, w n x 2 ≤ J (Fp - Fm) x 2 := by
    intro n
    induction n with
    | zero =>
      filter_upwards [h00, hμ] with x h1 hx
      change (0 : Lp E 2 μ) x 2 ≤ _
      rw [h1]; exact div_nonneg (sub_nonneg.2 (hle x hx)) (hP x hx).le
    | succ n ih => rw [hws n]; exact upper _ ih
  have hw0 : ∀ᵐ x ∂μ, w 0 x 2 = 0 := h00
  let v : X → ℝ := fun x => ⨆ n, w n x 2
  have hgood : ∀ᵐ x ∂μ, (∀ n, 0 ≤ w n x 2) ∧ (∀ n, w n x 2 ≤ J (Fp - Fm) x 2) ∧ Tendsto (fun n => w n x 2) atTop (𝓝 (v x)) := by
    filter_upwards [ae_all_iff.2 hwm, ae_all_iff.2 hwu, hw0] with x h1 h2 h3
    have hm : Monotone fun n => w n x 2 := monotone_nat_of_le_succ h1
    exact ⟨fun n => h3 ▸ hm (Nat.zero_le n), h2, tendsto_atTop_ciSup hm ⟨_, forall_mem_range.2 h2⟩⟩
  have hvm : AEStronglyMeasurable v μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hc2 (w n)).1) (hgood.mono fun x h => h.2.2)
  have hWc : MemLp (fun x => J (Fp - Fm) x 2) 2 μ :=
    hWL.of_le (comp_meas hWL.1 2) (Eventually.of_forall fun x => E_comp_le _ 2)
  have hvb : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ J (Fp - Fm) x 2 := by
    filter_upwards [hgood] with x h
    exact ⟨ge_of_tendsto' h.2.2 h.1, le_of_tendsto' h.2.2 h.2.1⟩
  have hvL : MemLp v 2 μ := hWc.of_le hvm (by
    filter_upwards [hvb] with x h
    rw [Real.norm_of_nonneg h.1]; exact h.2.trans (le_abs_self _))
  have hAv := AA_memLp hP hμ hpL hFpm hvL
  have hlim : Tendsto (fun n => (hAL (w n)).toLp _) atTop (𝓝 (hAv.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have h1 := dctL2 (μ := μ) (r := fun n x => 2 * (w n x 2 - v x)) (D := fun x => 2 * J (Fp - Fm) x 2) (hWc.const_mul 2)
      (fun n => ((hc2 (w n)).1.sub hvm).const_mul 2) (fun n => ?_) ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
      refine eLpNorm_mono_ae ?_
      filter_upwards [hμ] with x hx
      refine (E_norm_le _).trans ?_
      have := N_lip (a := w n x 2) (b := v x) (c := Fp x) (hP x hx)
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      simpa [AA] using this
    · filter_upwards [hgood, hvb] with x h h'
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_of_nonneg (h'.1.trans h'.2)]
      constructor <;> linarith [h.1 n, h.2.1 n]
    · filter_upwards [hgood] with x h
      simpa using (h.2.2.sub_const (v x)).const_mul 2
  let h : Lp E 2 μ := (H P μ).starProjection (hAv.toLp _)
  have hwl : Tendsto (fun n => w (n+1)) atTop (𝓝 h) := by
    simp_rw [hws]
    exact ((H P μ).starProjection.continuous.tendsto _).comp hlim
  have hhv : ∀ᵐ x ∂μ, h x 2 = v x := by
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hwl).exists_seq_tendsto_ae
    filter_upwards [hae, hgood] with x h1 h2
    have h3 := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).tendsto _).comp h1
    exact tendsto_nhds_unique h3 (h2.2.2.comp ((tendsto_add_atTop_nat 1).comp hns.tendsto_atTop))
  refine ⟨h, Submodule.starProjection_apply_mem _ _, ?_, hAL h, fun k hk => ?_⟩
  · filter_upwards [hhv, hvb, hμ] with x h1 h2 hx
    have hx1 := hP x hx
    rw [h1]
    refine ⟨mul_nonneg hx1.le h2.1, ?_⟩
    have := mul_le_mul_of_nonneg_left h2.2 hx1.le
    refine this.trans (le_of_eq ?_)
    simp [J]; field_simp
  · have : (hAL h).toLp _ = hAv.toLp _ := by
      rw [MemLp.toLp_eq_toLp_iff]
      filter_upwards [hhv] with x hx
      simp [AA, hx]
    rw [this]
    exact Submodule.starProjection_inner_eq_zero _ _ hk
end HM
end HMDsec

section HMEsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

def PP : Set X := Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
theorem PP_open : IsOpen PP := isOpen_Ioo.prod isOpen_Ioo
theorem PP_pos : ∀ x ∈ PP, 0 < x.1 := fun x hx => hx.1.1
noncomputable def mm : Measure X := (volume.restrict PP).withDensity fun x => ENNReal.ofReal x.1

theorem mm_ae : ∀ᵐ x ∂mm, x ∈ PP :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem PP_open.measurableSet)

instance : IsFiniteMeasure mm := by
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ x in PP, ENNReal.ofReal x.1 ≤ ∫⁻ x in PP, 1 := by
        refine setLIntegral_mono' PP_open.measurableSet fun x hx => ?_
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx.1.2.le
    _ = volume PP := by simp
    _ < ⊤ := by
        rw [PP, Measure.volume_eq_prod, Measure.prod_prod]
        simp [ENNReal.mul_lt_top]

theorem mm_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : X → F) :
    ∫ x, g x ∂mm = ∫ x in PP, x.1 • g x := by
  rw [mm, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun x => by simp)]
  refine setIntegral_congr_fun PP_open.measurableSet fun x hx => ?_
  simp [ENNReal.toReal_ofReal hx.1.1.le]

/-- divergence of a compactly supported field is zero -/
theorem div0 {φ : X → ℝ} (h : Tst PP φ) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g PP) (v : X) :
    ∫ x in PP, (g x * fderiv ℝ φ x v + φ x * fderiv ℝ g x v) = 0 ∧
    IntegrableOn (fun x => g x * fderiv ℝ φ x v) PP ∧ IntegrableOn (fun x => φ x * fderiv ℝ g x v) PP := by
  have hmul : ContDiffOn ℝ 1 (fun x => g x * φ x) PP := hg.mul h.1.contDiffOn
  obtain ⟨hT, hv⟩ := tst_comp PP_open h hmul (fun x _ h0 => by simp [h0])
  set G := PP.indicator fun x => g x * φ x
  have hGc : Continuous (fun x => fderiv ℝ G x v) := (hT.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGs : HasCompactSupport (fun x => fderiv ℝ G x v) := hT.2.1.fderiv_apply ℝ v
  have hi := hGc.integrable_of_hasCompactSupport hGs (μ := volume)
  have h0 : ∫ x, fderiv ℝ G x v = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure X)) (f := G) (g := fun _ => (1:ℝ)) (v := v)
      (by simpa using hi) (by simp) (by simpa using hT.1.continuous.integrable_of_hasCompactSupport hT.2.1)
      (fun x _ => hT.1.differentiable one_ne_zero x) (fun x _ => differentiableAt_const _)
    simpa using this
  have hfd : ∀ x ∈ PP, fderiv ℝ G x v = g x * fderiv ℝ φ x v + φ x * fderiv ℝ g x v := fun x hx => by
    rw [(hv x hx).2, fderiv_fun_mul ((hg.contDiffAt (PP_open.mem_nhds hx)).differentiableAt one_ne_zero)
      (h.1.differentiable one_ne_zero x)]
    simp
  have hsupp : ∀ x ∉ PP, fderiv ℝ G x v = 0 := fun x hx => by
    have : x ∉ tsupport G := fun h' => hx (hT.2.2 h')
    have h2 : fderiv ℝ G x = 0 := by
      by_contra hne; exact this (support_fderiv_subset ℝ (f := G) hne)
    rw [h2]; rfl
  have hloc : ∀ {k : X → ℝ}, ContinuousOn k PP → (∀ x, x ∉ tsupport φ → k x = 0) → IntegrableOn k PP := by
    intro k hk hk0
    have h1 : IntegrableOn k (tsupport φ) := (hk.mono h.2.2).integrableOn_compact h.2.1
    refine (h1.integrable_indicator (isClosed_tsupport φ).measurableSet).integrableOn.congr_fun (fun x _ => ?_) PP_open.measurableSet
    by_cases hx : x ∈ tsupport φ
    · exact indicator_of_mem hx k
    · rw [indicator_of_notMem hx, hk0 x hx]
  refine ⟨?_, hloc ?_ ?_, hloc ?_ ?_⟩
  · rw [← h0, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    exact setIntegral_congr_fun PP_open.measurableSet fun x hx => (hfd x hx).symm
  · exact hg.continuousOn.mul ((h.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  · intro x hx
    have h2 : fderiv ℝ φ x = 0 := by
      by_contra hne; exact hx (support_fderiv_subset ℝ (f := φ) hne)
    simp [h2]
  · exact h.1.continuous.continuousOn.mul ((hg.continuousOn_fderiv_of_isOpen PP_open le_rfl).clm_apply continuousOn_const)
  · intro x hx; simp [image_eq_zero_of_notMem_tsupport hx]

/-- slices -/
theorem slice1 {g : X → ℝ} {x : X} (hg : DifferentiableAt ℝ g x) {c : ℝ}
    (h : HasDerivAt (fun t => g (t, x.2)) c x.1) : fderiv ℝ g x (1,0) = c := by
  have h1 : HasDerivAt (fun t : ℝ => ((t, x.2) : X)) (1, 0) x.1 := (hasDerivAt_id x.1).prodMk (hasDerivAt_const _ _)
  exact (HasFDerivAt.comp_hasDerivAt x.1 (f := fun t : ℝ => ((t, x.2) : X)) (hl := hg.hasFDerivAt) h1).unique h
theorem slice2 {g : X → ℝ} {x : X} (hg : DifferentiableAt ℝ g x) {c : ℝ}
    (h : HasDerivAt (fun t => g (x.1, t)) c x.2) : fderiv ℝ g x (0,1) = c := by
  have h1 : HasDerivAt (fun t : ℝ => ((x.1, t) : X)) (0, 1) x.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id x.2)
  exact (HasFDerivAt.comp_hasDerivAt x.2 (f := fun t : ℝ => ((x.1, t) : X)) (hl := hg.hasFDerivAt) h1).unique h

end HM
end HMEsec

section HMF0sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem weak_form {F a b : X → ℝ} (ha : ContDiffOn ℝ 1 a PP) (hb : ContDiffOn ℝ 1 b PP)
    (h1 : ∀ x ∈ PP, x.1 * fderiv ℝ F x (1,0) = a x) (h2 : ∀ x ∈ PP, x.1 * fderiv ℝ F x (0,1) = b x)
    (hF : ContinuousOn F PP) {φ : X → ℝ} (hφ : Tst PP φ) :
    ∫ x, inner ℝ (Sp F x) (J φ x) ∂mm =
      ∫ x in PP, φ x * (Real.sin (2 * F x) / 2 / x.1 - (fderiv ℝ a x (1,0) + fderiv ℝ b x (0,1))) := by
  obtain ⟨a0, a1, a2⟩ := div0 hφ ha (1,0)
  obtain ⟨b0, b1, b2⟩ := div0 hφ hb (0,1)
  have hc : IntegrableOn (fun x => φ x * (Real.sin (2 * F x) / 2 / x.1)) PP := by
    have hk : ContinuousOn (fun x => φ x * (Real.sin (2 * F x) / 2 / x.1)) PP := by
      refine hφ.1.continuous.continuousOn.mul (ContinuousOn.div ?_ continuousOn_fst fun x hx => (PP_pos x hx).ne')
      exact (Real.continuous_sin.comp_continuousOn (hF.const_smul (2:ℝ))).div_const 2
    have h1 := (hk.mono hφ.2.2).integrableOn_compact (μ := volume) hφ.2.1
    refine (h1.integrable_indicator (isClosed_tsupport φ).measurableSet).integrableOn.congr_fun (fun x _ => ?_) PP_open.measurableSet
    by_cases hx : x ∈ tsupport φ
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]; simp [image_eq_zero_of_notMem_tsupport hx]
  rw [mm_int]
  have e : ∫ x in PP, x.1 • inner ℝ (Sp F x) (J φ x) =
      ∫ x in PP, ((a x * fderiv ℝ φ x (1,0) + φ x * fderiv ℝ a x (1,0)) +
        (b x * fderiv ℝ φ x (0,1) + φ x * fderiv ℝ b x (0,1))) +
        (φ x * (Real.sin (2 * F x) / 2 / x.1) - (φ x * fderiv ℝ a x (1,0) + φ x * fderiv ℝ b x (0,1))) := by
    refine setIntegral_congr_fun PP_open.measurableSet fun x hx => ?_
    have hx1 := PP_pos x hx
    simp only [E_inner, ← h1 x hx, ← h2 x hx, smul_eq_mul]
    change x.1 * (fderiv ℝ F x (1,0) * fderiv ℝ φ x (1,0) + fderiv ℝ F x (0,1) * fderiv ℝ φ x (0,1) +
      Real.sin (2 * F x) / 2 / x.1 * (φ x / x.1)) = _
    field_simp
    ring
  rw [e, integral_add, integral_add, a0, b0]
  · simp only [zero_add]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  · exact a1.add a2
  · exact b1.add b2
  · exact (a1.add a2).add (b1.add b2)
  · exact hc.sub (a2.add b2)

theorem sin2atan (q : ℝ) : Real.sin (2 * Real.arctan q) = 2 * q / (1 + q^2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h : Real.sqrt (1 + q^2) * Real.sqrt (1 + q^2) = 1 + q^2 := Real.mul_self_sqrt (by positivity)
  have h0 : Real.sqrt (1 + q^2) ≠ 0 := by positivity
  rw [show 2 * (q / √(1 + q ^ 2)) * (1 / √(1 + q ^ 2)) = 2 * q / (√(1 + q ^ 2) * √(1 + q ^ 2)) by ring, h]
theorem cos2atan (q : ℝ) : Real.cos (2 * Real.arctan q) = (1 - q^2) / (1 + q^2) := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp; ring

theorem cdAt {F : X → ℝ} (h : ContDiffOn ℝ 1 F PP) {x : X} (hx : x ∈ PP) : DifferentiableAt ℝ F x :=
  (h.contDiffAt (PP_open.mem_nhds hx)).differentiableAt one_ne_zero

end HM
end HMF0sec

section HMF1sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

noncomputable def Fp (m d : ℝ) (x : X) : ℝ :=
  Real.arctan ((x.2 + d) / x.1) + Real.arctan ((d - x.2) / x.1) + 2 * Real.arctan (2 * m * x.1)
noncomputable def ap (m d : ℝ) (x : X) : ℝ :=
  -(x.1 * (x.2 + d)) / (x.1^2 + (x.2 + d)^2) - x.1 * (d - x.2) / (x.1^2 + (d - x.2)^2) +
    4 * m * x.1 / (1 + (2 * m * x.1)^2)
noncomputable def bp (d : ℝ) (x : X) : ℝ :=
  x.1^2 / (x.1^2 + (x.2 + d)^2) - x.1^2 / (x.1^2 + (d - x.2)^2)

theorem Fp_cd (m d : ℝ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (Fp m d) PP := by
  have h : ∀ x ∈ PP, (x.1 : ℝ) ≠ 0 := fun x hx => (PP_pos x hx).ne'
  unfold Fp
  refine ContDiffOn.add (ContDiffOn.add ?_ ?_) ?_
  · exact Real.contDiff_arctan.comp_contDiffOn (ContDiffOn.div (by fun_prop) (by fun_prop) h)
  · exact Real.contDiff_arctan.comp_contDiffOn (ContDiffOn.div (by fun_prop) (by fun_prop) h)
  · exact contDiffOn_const.mul (Real.contDiff_arctan.comp_contDiffOn (by fun_prop))
theorem ap_cd (m d : ℝ) : ContDiffOn ℝ 1 (ap m d) PP := by
  have h : ∀ x ∈ PP, (0:ℝ) < x.1 := PP_pos
  unfold ap
  refine ContDiffOn.add (ContDiffOn.sub ?_ ?_) ?_
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => by have := h x hx; positivity
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => by have := h x hx; positivity
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => by positivity
theorem bp_cd (d : ℝ) : ContDiffOn ℝ 1 (bp d) PP := by
  have h : ∀ x ∈ PP, (0:ℝ) < x.1 := PP_pos
  unfold bp
  refine (ContDiffOn.sub ?_ ?_)
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => by have := h x hx; positivity
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => by have := h x hx; positivity

theorem Fp_d1 (m d : ℝ) {x : X} (hx : x ∈ PP) :
    fderiv ℝ (Fp m d) x (1,0) = -(x.2 + d) / (x.1^2 + (x.2 + d)^2) - (d - x.2) / (x.1^2 + (d - x.2)^2) +
      4 * m / (1 + (2 * m * x.1)^2) := by
  have hx1 := PP_pos x hx
  refine slice1 (cdAt (Fp_cd m d) hx) ?_
  have i := hasDerivAt_id x.1
  have h1 := ((hasDerivAt_const x.1 (x.2 + d)).div i hx1.ne').arctan
  have h2 := ((hasDerivAt_const x.1 (d - x.2)).div i hx1.ne').arctan
  have h3 := ((i.const_mul (2*m)).arctan).const_mul 2
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [id, Pi.div_apply]
  field_simp
  ring
theorem Fp_d2 (m d : ℝ) {x : X} (hx : x ∈ PP) :
    fderiv ℝ (Fp m d) x (0,1) = x.1 / (x.1^2 + (x.2 + d)^2) - x.1 / (x.1^2 + (d - x.2)^2) := by
  have hx1 := PP_pos x hx
  refine slice2 (cdAt (Fp_cd m d) hx) ?_
  have i := hasDerivAt_id x.2
  have h1 := ((i.add_const d).div_const x.1).arctan
  have h2 := ((i.const_sub d).div_const x.1).arctan
  refine ((h1.add h2).add_const (2 * Real.arctan (2 * m * x.1))).congr_deriv ?_
  simp only [id]
  field_simp
  ring
theorem ap_d (m d : ℝ) {x : X} (hx : x ∈ PP) :
    fderiv ℝ (ap m d) x (1,0) = -(x.2 + d) * ((x.2 + d)^2 - x.1^2) / (x.1^2 + (x.2 + d)^2)^2
      - (d - x.2) * ((d - x.2)^2 - x.1^2) / (x.1^2 + (d - x.2)^2)^2 +
      4 * m * (1 - (2 * m * x.1)^2) / (1 + (2 * m * x.1)^2)^2 := by
  have hx1 := PP_pos x hx
  refine slice1 (cdAt (ap_cd m d) hx) ?_
  have i := hasDerivAt_id x.1
  have h1 := ((i.mul_const (x.2 + d)).neg).div ((i.pow 2).add_const ((x.2 + d)^2)) (by simp only [id, Pi.pow_apply]; positivity)
  have h2 := (i.mul_const (d - x.2)).div ((i.pow 2).add_const ((d - x.2)^2)) (by simp only [id, Pi.pow_apply]; positivity)
  have h3 := (i.const_mul (4*m)).div (((i.const_mul (2*m)).pow 2).const_add 1) (by simp only [id, Pi.pow_apply]; positivity)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring
theorem bp_d (d : ℝ) {x : X} (hx : x ∈ PP) :
    fderiv ℝ (bp d) x (0,1) = -(2 * x.1^2 * (x.2 + d)) / (x.1^2 + (x.2 + d)^2)^2
      - 2 * x.1^2 * (d - x.2) / (x.1^2 + (d - x.2)^2)^2 := by
  have hx1 := PP_pos x hx
  refine slice2 (cdAt (bp_cd d) hx) ?_
  have i := hasDerivAt_id x.2
  have h1 := (hasDerivAt_const x.2 (x.1^2)).div (((i.add_const d).pow 2).const_add (x.1^2)) (by simp only [id, Pi.pow_apply]; positivity)
  have h2 := (hasDerivAt_const x.2 (x.1^2)).div (((i.const_sub d).pow 2).const_add (x.1^2)) (by simp only [id, Pi.pow_apply]; positivity)
  refine (h1.sub h2).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

theorem Fp_super {m d : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hd : 0 < d) (hd1 : d ≤ 1) {x : X} (hx : x ∈ PP) :
    fderiv ℝ (ap m d) x (1,0) + fderiv ℝ (bp d) x (0,1) ≤ Real.sin (2 * Fp m d x) / 2 / x.1 := by
  have hx1 := PP_pos x hx
  have hx2 : x.1 < 1 := hx.1.2
  have hz1 : -1 < x.2 := hx.2.1
  have hz2 : x.2 < 1 := hx.2.2
  rw [ap_d m d hx, bp_d d hx]
  obtain ⟨r, z⟩ := x
  simp only at *
  set u := (z + d) / r with hu
  set v := (d - z) / r with hv
  set β := 2 * m * r with hβ
  have eF : Fp m d (r, z) = Real.arctan u + Real.arctan v + 2 * Real.arctan β := rfl
  have hzu : z + d = u * r := by rw [hu]; field_simp
  have hzv : d - z = v * r := by rw [hv]; field_simp
  have hm' : m = β / (2 * r) := by rw [hβ]; field_simp
  have hD : (0:ℝ) < 1 + β^2 := by positivity
  have hU : (0:ℝ) < 1 + u^2 := by positivity
  have hVV : (0:ℝ) < 1 + v^2 := by positivity
  have lhs : -(z + d) * ((z + d)^2 - r^2) / (r^2 + (z + d)^2)^2 - (d - z) * ((d - z)^2 - r^2) / (r^2 + (d - z)^2)^2 +
      4 * m * (1 - β^2) / (1 + β^2)^2 + (-(2 * r^2 * (z + d)) / (r^2 + (z + d)^2)^2 - 2 * r^2 * (d - z) / (r^2 + (d - z)^2)^2)
      = (-(u / (1 + u^2)) - v / (1 + v^2) + 2 * β * (1 - β^2) / (1 + β^2)^2) / r := by
    rw [hzu, hzv, hm']
    have : r^2 + (u * r)^2 = r^2 * (1 + u^2) := by ring
    rw [this]
    have : r^2 + (v * r)^2 = r^2 * (1 + v^2) := by ring
    rw [this]
    field_simp
    ring
  rw [lhs]
  refine div_le_div_of_nonneg_right ?_ hx1.le
  -- trig
  set c1 := Real.cos (Real.arctan u)
  set c2 := Real.cos (Real.arctan v)
  have hc1 : c1^2 = 1 / (1 + u^2) := Real.cos_sq_arctan u
  have hc2 : c2^2 = 1 / (1 + v^2) := Real.cos_sq_arctan v
  have hs1 : Real.sin (Real.arctan u) = u * c1 := by
    have := Real.tan_arctan u
    rw [Real.tan_eq_sin_div_cos] at this
    have h0 := (Real.cos_arctan_pos u).ne'
    field_simp at this; linarith
  have hs2 : Real.sin (Real.arctan v) = v * c2 := by
    have := Real.tan_arctan v
    rw [Real.tan_eq_sin_div_cos] at this
    have h0 := (Real.cos_arctan_pos v).ne'
    field_simp at this; linarith
  have key : Real.sin (2 * Fp m d (r, z)) / 2 - (-(u / (1 + u^2)) - v / (1 + v^2) + 2 * β * (1 - β^2) / (1 + β^2)^2) =
      2 * c1^2 * c2^2 * (u + v) * ((1 - β^2) - 2 * β * u) * ((1 - β^2) - 2 * β * v) / (1 + β^2)^2 := by
    have e1 : 2 * Fp m d (r, z) = (2 * Real.arctan u + 2 * Real.arctan v) + 2 * (2 * Real.arctan β) := by rw [eF]; ring
    rw [e1, Real.sin_add, Real.sin_add, Real.cos_add, sin2atan, sin2atan, cos2atan, cos2atan, Real.sin_two_mul (2 * Real.arctan β),
      Real.cos_two_mul (2 * Real.arctan β), sin2atan, cos2atan, hc1, hc2]
    field_simp
    ring
  have huv : 0 ≤ u + v := by
    have : u + v = 2 * d / r := by rw [hu, hv]; ring
    rw [this]; positivity
  have hβ1 : β ≤ 1/5 := by rw [hβ]; nlinarith
  have hβ0 : 0 < β := by positivity
  have g1 : 0 ≤ (1 - β^2) - 2 * β * u := by
    have : 2 * β * u = 4 * m * (z + d) := by rw [hβ, hu]; field_simp; ring
    rw [this]
    have t1 : m * (z + d) ≤ m * 2 := mul_le_mul_of_nonneg_left (by linarith) hm.le
    have t2 : β^2 ≤ (1/5)^2 := pow_le_pow_left₀ hβ0.le hβ1 2
    linarith
  have g2 : 0 ≤ (1 - β^2) - 2 * β * v := by
    have : 2 * β * v = 4 * m * (d - z) := by rw [hβ, hv]; field_simp; ring
    rw [this]
    have t1 : m * (d - z) ≤ m * 2 := mul_le_mul_of_nonneg_left (by linarith) hm.le
    have t2 : β^2 ≤ (1/5)^2 := pow_le_pow_left₀ hβ0.le hβ1 2
    linarith
  have : 0 ≤ 2 * c1^2 * c2^2 * (u + v) * ((1 - β^2) - 2 * β * u) * ((1 - β^2) - 2 * β * v) / (1 + β^2)^2 := by positivity
  linarith

end HM
end HMF1sec

section HMF2asec
namespace HM
theorem sub_alg {m r X q lam1 lam2 : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hr : 0 < r) (hr1 : r < 1) (hX0 : 0 ≤ X)
    (eq : q = X + m * r + m * r^2) (hl1 : lam1^2 ≤ m * (X * r)) (hk1 : -lam2 ≤ m)
    (hk3 : 0 ≤ -lam2 → (-lam2)^3 ≤ m^3 * (X * r)^2) :
    0 ≤ (1 + q^2) * (3 * m * r^2 + r * lam2) + 2 * q * ((2 * X - m * r^2) * (2 * m * r + 3 * m * r^2) - lam1^2) := by
  have hmr : m * r ≤ 1/10 := by nlinarith
  have hmr0 : 0 < m * r := by positivity
  have hmr2 : m * r^2 ≤ 1/10 := by nlinarith
  have hqX : X ≤ q := by rw [eq]; linarith [mul_pos hm (pow_pos hr 2)]
  have hq0 : 0 ≤ q := hX0.trans hqX
  have b1 : 3 * m * X * r - 5 * m^2 * r^3 ≤ (2 * X - m * r^2) * (2 * m * r + 3 * m * r^2) - lam1^2 := by
    have t1 : 0 ≤ m * X * r^2 := by positivity
    have t2 : m^2 * r^4 ≤ m^2 * r^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le (by norm_num)) (by positivity)
    have t3 : (2 * X - m * r^2) * (2 * m * r + 3 * m * r^2) =
      4 * (m * (X * r)) + 6 * (m * X * r^2) - 2 * (m^2 * r^3) - 3 * (m^2 * r^4) := by ring
    rw [t3]; linarith
  have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 2 * q)
  have b3 : 2 * q * (5 * m^2 * r^3) ≤ (1 + q^2) * (m * r^2 / 2) := by
    have h1 : 5 * m^2 * r^3 ≤ m * r^2 / 2 := by
      have h2 : 0 ≤ m * r^2 := by positivity
      have := mul_le_mul_of_nonneg_left hmr h2
      linarith
    have h2q : 2 * q ≤ 1 + q^2 := by linarith [sq_nonneg (q - 1), show (q-1)^2 = q^2 - 2*q + 1 by ring]
    exact mul_le_mul h2q h1 (by positivity) (by positivity)
  suffices h : 0 ≤ (1 + q^2) * (5/2 * m * r^2 + r * lam2) + 6 * q * m * X * r by
    have e1 : 2 * q * (3 * m * X * r - 5 * m^2 * r^3) = 6 * q * m * X * r - 2 * q * (5 * m^2 * r^3) := by ring
    have e2 : (1 + q^2) * (3 * m * r^2 + r * lam2) = (1 + q^2) * (5/2 * m * r^2 + r * lam2) + (1 + q^2) * (m * r^2 / 2) := by ring
    rw [e1] at b2; rw [e2]; linarith
  by_cases hc : -(2 * m * r) ≤ lam2
  · have h1 := mul_le_mul_of_nonneg_left hc hr.le
    have h2 : 0 ≤ m * r^2 := by positivity
    have : 0 ≤ 5/2 * m * r^2 + r * lam2 := by linarith [show r * -(2 * m * r) = -2 * (m * r^2) by ring]
    positivity
  · push_neg at hc
    obtain ⟨k, rfl⟩ : ∃ k, lam2 = -k := ⟨-lam2, by ring⟩
    rw [neg_neg] at hk1 hk3
    have hkr : 2 * m * r < k := by linarith
    have hk0 : 0 < k := lt_trans (by positivity) hkr
    have h3 := hk3 hk0.le
    have hmX : k ≤ m * X^2 := by
      by_contra hcon
      push_neg at hcon
      have e3 : m^3 * (X * r)^2 = (m * X^2) * (m * r)^2 := by ring
      rw [e3] at h3
      have h4 : (m * r)^2 < k^2 := pow_lt_pow_left₀ (by linarith) hmr0.le two_ne_zero
      have h5 : (m * X^2) * (m * r)^2 ≤ (m * X^2) * k^2 := mul_le_mul_of_nonneg_left h4.le (by positivity)
      have h6 : (m * X^2) * k^2 < k * k^2 := mul_lt_mul_of_pos_right hcon (by positivity)
      linarith [show k * k^2 = k^3 by ring]
    obtain ⟨y, hy⟩ : ∃ y, y = m * r + m * r^2 := ⟨_, rfl⟩
    have hq : q = X + y := by rw [eq, hy]; ring
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have hy1 : y ≤ 1/5 := by linarith
    have h7 : (1 + q^2) * k ≤ 6 * q * m * X := by
      have a1 : k * (q * X) ≤ m * (q * X) := mul_le_mul_of_nonneg_right hk1 (by positivity)
      have a2 : k * (X * y) ≤ m * (X * q) :=
        mul_le_mul hk1 (mul_le_mul_of_nonneg_left (by linarith) hX0) (by positivity) hm.le
      have a3 : k * (1 + y^2) ≤ k * 2 := mul_le_mul_of_nonneg_left (by nlinarith) hk0.le
      have a4 : m * X^2 ≤ m * (q * X) := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqX hX0) hm.le
      have e : (1 + q^2) * k = k * (q * X) + k * (X * y) + k * (1 + y^2) := by rw [hq]; ring
      have e' : 6 * q * m * X = 6 * (m * (q * X)) := by ring
      have e'' : m * (X * q) = m * (q * X) := by ring
      have : 0 ≤ m * (q * X) := by positivity
      rw [e, e']; linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hr.le
    have h9 : 0 ≤ (1 + q^2) * (5/2 * m * r^2) := by positivity
    have e : (1 + q^2) * (5/2 * m * r^2 + r * -k) = (1 + q^2) * (5/2 * m * r^2) - (1 + q^2) * k * r := by ring
    rw [e]; linarith
end HM
end HMF2asec

section HMF2sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem hasDerivAt_maxcube (s : ℝ) : HasDerivAt (fun s : ℝ => (max s 0)^3) (3 * (max s 0)^2) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have : (fun s : ℝ => (max s 0)^3) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with t ht
      simp [max_eq_right ht.le]
    rw [max_eq_right h.le]
    simpa using (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [hasDerivAt_iff_isLittleO]
    simp only [max_self, mul_zero, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have : (fun x : ℝ => (max x 0)^3) =O[𝓝 0] fun x => x^3 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
      rcases le_total x 0 with h | h <;> simp [h]
    exact this.trans_isLittleO (by simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 3) (by norm_num))
  · have : (fun s : ℝ => (max s 0)^3) =ᶠ[𝓝 s] fun s => s^3 := by
      filter_upwards [lt_mem_nhds h] with t ht
      simp [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    exact ((hasDerivAt_pow 3 s).congr_of_eventuallyEq this).congr_deriv (by norm_num)

noncomputable def pz (d z : ℝ) : ℝ := max (d^2 - z^2) 0
noncomputable def l0 (L d z : ℝ) : ℝ := L * (pz d z)^3
noncomputable def l1 (L d z : ℝ) : ℝ := -6 * L * z * (pz d z)^2
noncomputable def l2 (L d z : ℝ) : ℝ := L * (24 * z^2 * pz d z - 6 * (pz d z)^2)

theorem l0_d (L d z : ℝ) : HasDerivAt (l0 L d) (l1 L d z) z := by
  have h1 : HasDerivAt (fun z : ℝ => d^2 - z^2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub (d^2))
  have := ((hasDerivAt_maxcube (d^2 - z^2)).comp z h1).const_mul L
  refine this.congr_deriv ?_
  unfold l1 pz; ring
theorem l1_d (L d z : ℝ) : HasDerivAt (l1 L d) (l2 L d z) z := by
  have h1 : HasDerivAt (fun z : ℝ => d^2 - z^2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub (d^2))
  have := ((hasDerivAt_id z).const_mul (-6 * L)).mul ((hasDerivAt_maxsq (d^2 - z^2)).comp z h1)
  refine this.congr_deriv ?_
  simp only [id, Function.comp]
  unfold l2 pz; ring
theorem l1_cd (L d : ℝ) : ContDiff ℝ 1 (l1 L d) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (l1_d L d s).differentiableAt, ?_⟩
  have : deriv (l1 L d) = l2 L d := funext fun s => (l1_d L d s).deriv
  rw [this]; unfold l2 pz; fun_prop
theorem l0_cd (L d : ℝ) : ContDiff ℝ 1 (l0 L d) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (l0_d L d s).differentiableAt, ?_⟩
  have : deriv (l0 L d) = l1 L d := funext fun s => (l0_d L d s).deriv
  rw [this]; exact (l1_cd L d).continuous

noncomputable def qq (m L d : ℝ) (x : X) : ℝ := l0 L d x.2 / x.1 + m * x.1 + m * x.1^2
noncomputable def Fm (m L d : ℝ) (x : X) : ℝ := 2 * Real.arctan (qq m L d x)
noncomputable def am (m L d : ℝ) (x : X) : ℝ :=
  2 * (-(l0 L d x.2) / x.1 + m * x.1 + 2 * m * x.1^2) / (1 + qq m L d x^2)
noncomputable def bm (m L d : ℝ) (x : X) : ℝ := 2 * l1 L d x.2 / (1 + qq m L d x^2)

theorem qq_cd (m L d : ℝ) : ContDiffOn ℝ 1 (qq m L d) PP := by
  have h : ∀ x ∈ PP, (x.1 : ℝ) ≠ 0 := fun x hx => (PP_pos x hx).ne'
  have := (l0_cd L d).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  unfold qq
  exact ((this.contDiffOn.div contDiff_fst.contDiffOn h).add (by fun_prop)).add (by fun_prop)
theorem Fm_cd (m L d : ℝ) : ContDiffOn ℝ 1 (Fm m L d) PP :=
  contDiffOn_const.mul (Real.contDiff_arctan.comp_contDiffOn (qq_cd m L d))
theorem am_cd (m L d : ℝ) : ContDiffOn ℝ 1 (am m L d) PP := by
  have h : ∀ x ∈ PP, (x.1 : ℝ) ≠ 0 := fun x hx => (PP_pos x hx).ne'
  have := (l0_cd L d).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  unfold am
  refine ContDiffOn.div ?_ (contDiffOn_const.add ((qq_cd m L d).pow 2)) fun x _ => by positivity
  exact contDiffOn_const.mul (((this.neg.contDiffOn.div contDiff_fst.contDiffOn h).add (by fun_prop)).add (by fun_prop))
theorem bm_cd (m L d : ℝ) : ContDiffOn ℝ 1 (bm m L d) PP := by
  have := (l1_cd L d).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  unfold bm
  exact (contDiffOn_const.mul this.contDiffOn).div (contDiffOn_const.add ((qq_cd m L d).pow 2)) fun x _ => by positivity

theorem qq_s1 (m L d : ℝ) {x : X} (hx1 : 0 < x.1) :
    HasDerivAt (fun t => qq m L d (t, x.2)) (-(l0 L d x.2) / x.1^2 + m + 2 * m * x.1) x.1 := by
  have i := hasDerivAt_id x.1
  have := (((hasDerivAt_const x.1 (l0 L d x.2)).div i hx1.ne').add (i.const_mul m)).add ((i.pow 2).const_mul m)
  refine this.congr_deriv ?_
  simp only [id]; field_simp; ring
theorem qq_s2 (m L d : ℝ) (x : X) :
    HasDerivAt (fun t => qq m L d (x.1, t)) (l1 L d x.2 / x.1) x.2 :=
  (((l0_d L d x.2).div_const x.1).add_const (m * x.1)).add_const (m * x.1^2)

theorem Fm_d1 (m L d : ℝ) {x : X} (hx : x ∈ PP) : x.1 * fderiv ℝ (Fm m L d) x (1,0) = am m L d x := by
  have hx1 := PP_pos x hx
  rw [slice1 (cdAt (Fm_cd m L d) hx) (((qq_s1 m L d hx1).arctan).const_mul 2)]
  unfold am; field_simp
theorem Fm_d2 (m L d : ℝ) {x : X} (hx : x ∈ PP) : x.1 * fderiv ℝ (Fm m L d) x (0,1) = bm m L d x := by
  have hx1 := PP_pos x hx
  rw [slice2 (cdAt (Fm_cd m L d) hx) (((qq_s2 m L d x).arctan).const_mul 2)]
  unfold bm; field_simp

theorem l1_sq {m d L z : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hL : L = m^3/216) (hd : 0 < d) (hd1 : d ≤ 1) (hz : |z| ≤ 1) :
    (l1 L d z)^2 ≤ m * l0 L d z := by
  have hL0 : 0 < L := by rw [hL]; positivity
  have hp0 : 0 ≤ pz d z := le_max_right _ _
  have hp1 : pz d z ≤ 1 := max_le (by nlinarith [sq_nonneg z]) zero_le_one
  have hl0 : 0 ≤ l0 L d z := by unfold l0; positivity
  have e1 : (l1 L d z)^2 = l0 L d z * (36 * L * z^2 * pz d z) := by unfold l1 l0; ring
  rw [e1, mul_comm m]
  refine mul_le_mul_of_nonneg_left ?_ hl0
  have a1 : z^2 * pz d z ≤ 1 := by
    have : z^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz
    exact mul_le_one₀ this hp0 hp1
  have : 36 * L ≤ m := by
    rw [hL]; nlinarith [pow_pos hm 3, mul_pos hm hm, mul_le_mul hm1 hm1 hm.le (by norm_num)]
  nlinarith [mul_nonneg hL0.le (sub_nonneg.2 a1)]

theorem Fm_sub {m d L : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hL : L = m^3/216) (hd : 0 < d) (hd1 : d ≤ 1) {x : X} (hx : x ∈ PP) :
    Real.sin (2 * Fm m L d x) / 2 / x.1 ≤ fderiv ℝ (am m L d) x (1,0) + fderiv ℝ (bm m L d) x (0,1) := by
  have hx1 := PP_pos x hx
  have hx2 : x.1 < 1 := hx.1.2
  have hz1 : -1 < x.2 := hx.2.1
  have hz2 : x.2 < 1 := hx.2.2
  have i := hasDerivAt_id x.1
  have hq1 := qq_s1 m L d hx1
  have hq2 := qq_s2 m L d x
  have D0 : (0:ℝ) < 1 + qq m L d x^2 := by positivity
  have d1 := slice1 (cdAt (am_cd m L d) hx) (((((hasDerivAt_const x.1 (-(l0 L d x.2))).div i hx1.ne').add (i.const_mul m)).add
    ((i.pow 2).const_mul (2*m))).const_mul 2 |>.div ((hq1.pow 2).const_add 1) D0.ne')
  have d2 := slice2 (cdAt (bm_cd m L d) hx) (((l1_d L d x.2).const_mul 2).div ((hq2.pow 2).const_add 1) D0.ne')
  rw [d1, d2]
  have hL0 : 0 < L := by rw [hL]; positivity
  have hp0 : 0 ≤ pz d x.2 := le_max_right _ _
  have hp1 : pz d x.2 ≤ 1 := max_le (by nlinarith [sq_nonneg x.2]) zero_le_one
  have eq : qq m L d x = l0 L d x.2 / x.1 + m * x.1 + m * x.1^2 := rfl
  have hl0 : 0 ≤ l0 L d x.2 := by unfold l0; positivity
  have hl1 : (l1 L d x.2)^2 ≤ m * l0 L d x.2 := l1_sq hm hm1 hL hd hd1 (abs_le.2 ⟨hz1.le, hz2.le⟩)
  have hk : -(l2 L d x.2) ≤ 6 * L * (pz d x.2)^2 := by unfold l2; nlinarith [mul_nonneg (mul_nonneg hL0.le (sq_nonneg x.2)) hp0]
  have hk1 : -(l2 L d x.2) ≤ m := by
    have : (pz d x.2)^2 ≤ 1 := pow_le_one₀ hp0 hp1
    have h36 : 36 * L ≤ m := by
      rw [hL]; nlinarith [pow_pos hm 3, mul_pos hm hm, mul_le_mul hm1 hm1 hm.le (by norm_num)]
    nlinarith
  have hk3 : 0 ≤ -(l2 L d x.2) → (-(l2 L d x.2))^3 ≤ m^3 * (l0 L d x.2)^2 := by
    intro h0
    calc (-(l2 L d x.2))^3 ≤ (6 * L * (pz d x.2)^2)^3 := pow_le_pow_left₀ h0 hk 3
      _ = (216 * L) * (l0 L d x.2)^2 := by unfold l0; ring
      _ = _ := by rw [hL]; ring
  have es : Real.sin (2 * Fm m L d x) / 2 = 2 * qq m L d x * (1 - qq m L d x^2) / (1 + qq m L d x^2)^2 := by
    unfold Fm
    rw [Real.sin_two_mul, sin2atan, cos2atan]; field_simp
  rw [es]
  obtain ⟨r, z⟩ := x
  simp only [id, Pi.div_apply, Pi.pow_apply, Pi.add_apply] at *
  set q := qq m L d (r, z) with hq
  set lam := l0 L d z
  set lam1 := l1 L d z
  set lam2 := l2 L d z
  set X := lam / r with hX
  have elam : lam = X * r := by rw [hX]; field_simp
  have hX0 : 0 ≤ X := by positivity
  have main : 0 ≤ (1 + q^2) * (3 * m * r^2 + r * lam2) + 2 * q * ((2 * X - m * r^2) * (2 * m * r + 3 * m * r^2) - lam1^2) := by
    rw [elam] at hl1 hk3
    exact sub_alg hm hm1 hx1 hx2 hX0 eq hl1 hk1 hk3
  rw [← sub_nonneg]
  have fin : ∀ y, y = 2 / (r * (1 + q^2)^2) * ((1 + q^2) * (3 * m * r^2 + r * lam2) + 2 * q * ((2 * X - m * r^2) * (2 * m * r + 3 * m * r^2) - lam1^2)) → 0 ≤ y := by
    intro y hy; rw [hy]; positivity
  apply fin
  have hq' : q = X + m * r + m * r^2 := eq
  have hlr : lam = X * r := elam
  rw [hlr]
  have hD : (1 + q^2) ≠ 0 := D0.ne'
  field_simp
  rw [hq']
  ring
end HM
end HMF2sec

section HMGsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem atan_le {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  by_contra h
  push_neg at h
  have h1 := Real.lt_tan (lt_of_le_of_lt ht h) (Real.arctan_lt_pi_div_two t)
  rw [Real.tan_arctan] at h1
  exact absurd h1 (by linarith)

theorem atan_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.arctan (x + y) ≤ Real.arctan x + Real.arctan y := by
  rcases lt_or_ge (x * y) 1 with h | h
  · rw [Real.arctan_add h]
    refine Real.arctan_mono ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]
  · have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0] at h; norm_num at h
    have h1 : x⁻¹ ≤ y := by rw [inv_le_iff_one_le_mul₀ hx0]; linarith
    have h2 := Real.arctan_mono h1
    rw [Real.arctan_inv_of_pos hx0] at h2
    linarith [Real.arctan_lt_pi_div_two (x + y)]

theorem absint : IntegrableOn (fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (Ioo (-2:ℝ) 2) := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(3/4) : ℝ)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h1' : IntegrableOn (fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (Ioc 0 2) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 h1).congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp only [abs_of_pos hx.1]
  have h2' : IntegrableOn (fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (Ico (-2) 0) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (s := Ioc 0 2)
    have h3 := this.2 h1'
    refine (h3.congr_fun (g := fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (fun x _ => by simp) (measurableSet_Ioc.preimage measurable_neg)).mono_set ?_
    intro x hx; simp only [mem_preimage, mem_Ioc]; constructor <;> linarith [hx.1, hx.2]
  refine (h2'.union h1' |>.union (integrableOn_singleton (f := fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (x := (0:ℝ)) (hx := by simp))).mono_set ?_
  intro x hx
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inl (Or.inl ⟨hx.1.le, h⟩)
  · exact Or.inr h
  · exact Or.inl (Or.inr ⟨h, hx.2.le⟩)

noncomputable def G0 : ℝ := ∫ s in Ioo (-2:ℝ) 2, |s| ^ (-(3/4) : ℝ)

theorem shint {d : ℝ} (hd : |d| ≤ 1) : IntegrableOn (fun z : ℝ => |z - d| ^ (-(3/4) : ℝ)) (Ioo (-1:ℝ) 1) ∧
    ∫ z in Ioo (-1:ℝ) 1, |z - d| ^ (-(3/4) : ℝ) ≤ G0 := by
  have mp := measurePreserving_sub_right (volume : Measure ℝ) d
  have me : MeasurableEmbedding fun z : ℝ => z - d := (Homeomorph.subRight d).measurableEmbedding
  have h1 := (mp.integrableOn_comp_preimage me (f := fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (s := Ioo (-2) 2)).2 absint
  have h2 := mp.setIntegral_preimage_emb me (fun s : ℝ => |s| ^ (-(3/4) : ℝ)) (Ioo (-2) 2)
  have hsub : Ioo (-1:ℝ) 1 ⊆ (fun z : ℝ => z - d) ⁻¹' Ioo (-2) 2 := by
    intro z hz; have := abs_le.1 hd
    simp only [mem_preimage, mem_Ioo]; constructor <;> linarith [hz.1, hz.2]
  refine ⟨h1.mono_set hsub, ?_⟩
  rw [G0, ← h2]
  exact setIntegral_mono_set h1 (Eventually.of_forall fun z => by positivity) (Eventually.of_forall hsub)

noncomputable def Psi (d : ℝ) (x : X) : ℝ :=
  x.1 ^ (-(15/16) : ℝ) * (|x.2 - d| ^ (-(3/4) : ℝ) + |x.2 - -d| ^ (-(3/4) : ℝ))
noncomputable def R0 : ℝ := ∫ r in Ioo (0:ℝ) 1, r ^ (-(15/16) : ℝ)

theorem Psi_int {d : ℝ} (hd : |d| ≤ 1) : IntegrableOn (Psi d) PP ∧ ∫ x in PP, Psi d x ≤ R0 * (2 * G0) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-(15/16) : ℝ)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  obtain ⟨a1, a2⟩ := shint hd
  obtain ⟨b1, b2⟩ := shint (d := -d) (by rwa [abs_neg])
  have h2 := a1.add b1
  constructor
  · have := Integrable.mul_prod (L := ℝ) h1 h2
    rw [Measure.prod_restrict] at this
    exact this
  · have := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (fun r : ℝ => r ^ (-(15/16) : ℝ))
      (fun z : ℝ => |z - d| ^ (-(3/4) : ℝ) + |z - -d| ^ (-(3/4) : ℝ)) (Ioo 0 1) (Ioo (-1) 1)
    change ∫ x in Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1, Psi d x ∂(volume.prod volume) ≤ _
    refine (le_of_eq this).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (setIntegral_nonneg measurableSet_Ioo fun r hr => Real.rpow_nonneg hr.1.le _)
    rw [integral_add a1 b1]; linarith

theorem lemA {r d : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) :
    d^2 / (r^2 + d^2) ≤ d ^ (1/16 : ℝ) * r ^ (-(11/16) : ℝ) := by
  have h0 : (d / r) ^ (1/16 : ℝ) ≤ d ^ (1/16 : ℝ) * r ^ (-(11/16) : ℝ) := by
    rw [Real.div_rpow hd.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)) (by positivity)
  refine le_trans ?_ h0
  rcases le_total d r with h | h
  · have h1 : d / r ≤ 1 := (div_le_one hr).2 h
    calc d^2 / (r^2 + d^2) ≤ d^2 / r^2 := by gcongr; nlinarith
      _ = (d / r) ^ (2:ℝ) := by rw [Real.rpow_two, div_pow]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 (by norm_num)
  · calc d^2 / (r^2 + d^2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      _ ≤ _ := Real.one_le_rpow ((one_le_div hr).2 h) (by norm_num)

theorem lemB {r w : ℝ} (hr : 0 < r) (hw : w ≠ 0) :
    r / (r^2 + w^2) ≤ r ^ (-(1/4) : ℝ) * |w| ^ (-(3/4) : ℝ) := by
  have hw0 : 0 < |w| := abs_pos.2 hw
  have h1 : r ^ (5/4 : ℝ) * |w| ^ (3/4 : ℝ) ≤ r^2 + w^2 := by
    set M := max r |w|
    have hM : 0 < M := lt_max_of_lt_left hr
    calc _ ≤ M ^ (5/4 : ℝ) * M ^ (3/4 : ℝ) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = M^2 := by rw [← Real.rpow_add hM]; norm_num
      _ ≤ _ := by
          rcases max_choice r |w| with h | h
          · change (max r |w|)^2 ≤ _; rw [h]; nlinarith [sq_nonneg w]
          · change (max r |w|)^2 ≤ _; rw [h, sq_abs]; nlinarith [sq_nonneg r]
  calc r / (r^2 + w^2) ≤ r / (r ^ (5/4 : ℝ) * |w| ^ (3/4 : ℝ)) := by gcongr
    _ = _ := by
      rw [Real.rpow_neg hw0.le, show (-(1/4) : ℝ) = 1 - 5/4 by norm_num, Real.rpow_sub hr, Real.rpow_one]
      field_simp

theorem C1 {d : ℝ} (hd : 0 < d) {x : X} (hx : x ∈ PP) (h1 : x.2 ≠ d) (h2 : x.2 ≠ -d) :
    x.1 * (4 * d^2 / ((x.1^2 + (x.2 + d)^2) * (x.1^2 + (d - x.2)^2))) ≤ 2 * d ^ (1/16 : ℝ) * Psi d x := by
  obtain ⟨r, z⟩ := x
  have hr : 0 < r := hx.1.1
  have hr1 : r < 1 := hx.1.2
  simp only at *
  have e1 := lemB hr (sub_ne_zero.2 h1)
  have e2 := lemB hr (sub_ne_zero.2 h2)
  have e3 := lemA hr hr1.le hd
  have hz1 : (z - -d)^2 = (z + d)^2 := by ring
  have hz2 : (z - d)^2 = (d - z)^2 := by ring
  rw [hz2] at e1; rw [hz1] at e2
  set A := r^2 + (z + d)^2 with hA
  set B := r^2 + (d - z)^2 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hAB : 2 * (r^2 + d^2) ≤ A + B := by rw [hA, hB]; nlinarith [sq_nonneg z]
  have k1 : r * (4 * d^2 / (A * B)) = 4 * d^2 / (A + B) * (r / B + r / A) := by field_simp
  have k2 : 4 * d^2 / (A + B) ≤ 2 * (d^2 / (r^2 + d^2)) := by
    calc 4 * d^2 / (A + B) ≤ 4 * d^2 / (2 * (r^2 + d^2)) := by gcongr
      _ = _ := by field_simp; norm_num
  rw [k1]
  calc _ ≤ (2 * (d ^ (1/16 : ℝ) * r ^ (-(11/16) : ℝ))) *
        (r ^ (-(1/4) : ℝ) * |z - d| ^ (-(3/4) : ℝ) + r ^ (-(1/4) : ℝ) * |z - -d| ^ (-(3/4) : ℝ)) := by
        refine mul_le_mul (k2.trans (by linarith)) (add_le_add e1 e2) (by positivity) (by positivity)
    _ = 2 * d ^ (1/16 : ℝ) * Psi d (r, z) := by
        unfold Psi
        have : r ^ (-(15/16) : ℝ) = r ^ (-(11/16) : ℝ) * r ^ (-(1/4) : ℝ) := by rw [← Real.rpow_add hr]; norm_num
        simp only [this]; ring

/-- the segment region -/
theorem C2 {d L : ℝ} (hd : 0 < d) (hL : 0 < L) {r z : ℝ} (hr : 0 < r) (hr1 : r < 1) (hp : r^2 < d^2 - z^2)
    {q s : ℝ} (hs0 : 0 ≤ s) (hq : L * (d^2 - z^2)^3 / r ≤ q) (hs : s ≤ Real.pi - 2 * Real.arctan q) :
    s^2 / r ≤ 16 * L ^ (-(1/8) : ℝ) * d ^ (1/16 : ℝ) * Psi d (r, z) := by
  set p := d^2 - z^2 with hpdef
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hrd : r < d := by nlinarith [sq_nonneg z]
  set y := r / (L * p^3) with hy
  have hy0 : 0 < y := by positivity
  have hsq : s^2 ≤ 16 * y ^ (1/8 : ℝ) := by
    rcases le_total y 1 with h | h
    · have h1 : s ≤ 2 * y := by
        have h2 : Real.pi - 2 * Real.arctan q = 2 * Real.arctan (q⁻¹) := by rw [Real.arctan_inv_of_pos hq0]; ring
        have h3 : Real.arctan (q⁻¹) ≤ q⁻¹ := atan_le (by positivity)
        have h4 : q⁻¹ ≤ y := by
          rw [hy, ← inv_div]; exact inv_anti₀ (by positivity) hq
        linarith
      have h5 : y^2 ≤ y ^ (1/8 : ℝ) := by
        rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hy0 h (by norm_num)
      nlinarith
    · have h1 : s ≤ 4 := by
        have : 0 ≤ Real.arctan q := (Real.arctan_nonneg).2 hq0.le
        linarith [Real.pi_le_four]
      have h2 : 1 ≤ y ^ (1/8 : ℝ) := Real.one_le_rpow h (by norm_num)
      nlinarith
  have hpow : y ^ (1/8 : ℝ) = r ^ (1/8 : ℝ) * L ^ (-(1/8) : ℝ) * p ^ (-(3/8) : ℝ) := by
    rw [hy, Real.div_rpow hr.le (by positivity), Real.mul_rpow hL.le (by positivity), ← Real.rpow_natCast p 3,
      ← Real.rpow_mul hp0.le, Real.rpow_neg hL.le, Real.rpow_neg hp0.le]
    norm_num
    field_simp
  -- p^{-3/8} ≤ sum
  have habs : |z| < d := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg r]) hd.le
  have hz := abs_lt.1 habs
  have hP : p ^ (-(3/8) : ℝ) ≤ |z - d| ^ (-(3/4) : ℝ) + |z - -d| ^ (-(3/4) : ℝ) := by
    have key : ∀ t : ℝ, 0 < t → t^2 ≤ p → p ^ (-(3/8) : ℝ) ≤ t ^ (-(3/4) : ℝ) := by
      intro t ht htp
      calc p ^ (-(3/8) : ℝ) ≤ (t^2) ^ (-(3/8) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) htp (by norm_num)
        _ = _ := by rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num
    rcases le_total 0 z with h | h
    · have := key (d - z) (by linarith) (by rw [hpdef]; nlinarith)
      rw [abs_sub_comm z d, abs_of_pos (by linarith : 0 < d - z)]
      have : 0 ≤ |z - -d| ^ (-(3/4) : ℝ) := by positivity
      linarith
    · have := key (z - -d) (by linarith) (by rw [hpdef]; nlinarith)
      rw [abs_of_pos (by linarith : 0 < z - -d)]
      have : 0 ≤ |z - d| ^ (-(3/4) : ℝ) := by positivity
      linarith
  have hrr : r ^ (1/8 : ℝ) / r ≤ d ^ (1/16 : ℝ) * r ^ (-(15/16) : ℝ) := by
    have e : r ^ (1/8 : ℝ) / r = r ^ (1/16 : ℝ) * r ^ (-(15/16) : ℝ) := by
      rw [← Real.rpow_add hr]
      nth_rewrite 2 [← Real.rpow_one r]
      rw [← Real.rpow_sub hr]; norm_num
    rw [e]; gcongr
  calc s^2 / r ≤ 16 * y ^ (1/8 : ℝ) / r := by gcongr
    _ = 16 * L ^ (-(1/8) : ℝ) * (r ^ (1/8 : ℝ) / r) * p ^ (-(3/8) : ℝ) := by rw [hpow]; ring
    _ ≤ 16 * L ^ (-(1/8) : ℝ) * (d ^ (1/16 : ℝ) * r ^ (-(15/16) : ℝ)) *
        (|z - d| ^ (-(3/4) : ℝ) + |z - -d| ^ (-(3/4) : ℝ)) := by gcongr
    _ = _ := by unfold Psi; ring

/-- L² criterion -/
theorem L2maj {h B : X → ℝ} (hm : ContinuousOn h PP) (hB : IntegrableOn B PP)
    (hle : ∀ᵐ x ∂(volume.restrict PP), x.1 * h x ^ 2 ≤ B x) :
    MemLp h 2 mm ∧ ∫ x, h x ^ 2 ∂mm ≤ ∫ x in PP, B x := by
  have hae : AEStronglyMeasurable h (volume.restrict PP) := hm.aestronglyMeasurable PP_open.measurableSet
  have hi : IntegrableOn (fun x => x.1 * h x ^ 2) PP := by
    refine hB.mono' (measurable_fst.aestronglyMeasurable.mul (hae.pow 2)) ?_
    filter_upwards [hle, ae_restrict_mem PP_open.measurableSet] with x h1 hx
    have := PP_pos x hx
    rw [Real.norm_of_nonneg (by positivity)]; exact h1
  constructor
  · have hae' : AEStronglyMeasurable h mm := hae.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [memLp_two_iff_integrable_sq hae']
    rw [mm, integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun x => by simp)]
    refine hi.congr_fun (fun x hx => ?_) PP_open.measurableSet
    simp [ENNReal.toReal_ofReal (PP_pos x hx).le]
  · rw [mm_int]
    refine integral_mono_ae hi hB ?_
    exact hle

theorem ae_ne (d : ℝ) : ∀ᵐ x : X ∂(volume.restrict PP), x.2 ≠ d := by
  refine ae_restrict_of_ae ?_
  have h : ∀ᵐ z : ℝ, z ≠ d := by simp [ae_iff]
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae h
end HM
end HMGsec

section HMKsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem memLp_vec {μ : Measure X} {a b c : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) :
    MemLp (fun x => (!₂[a x, b x, c x] : E)) 2 μ := by
  refine ((ha.norm.add hb.norm).add hc.norm).of_le (vec_meas ha.1 hb.1 hc.1) (Eventually.of_forall fun x => ?_)
  refine (E_norm_le _).trans ?_
  exact le_abs_self _

theorem cdAt' {F : X → ℝ} (h : ContDiffOn ℝ 1 F PP) {x : X} (hx : x ∈ PP) : DifferentiableAt ℝ F x :=
  (h.contDiffAt (PP_open.mem_nhds hx)).differentiableAt one_ne_zero

/-- The weak equation tested with `η (cos f · α - sin f · β)`, `f = Fp - r h₂`; here `a = ηα`, `b = ηβ`. -/
theorem test_mem {h : Lp E 2 mm} (hh : h ∈ H PP mm) {F : X → ℝ} (hF : ContDiffOn ℝ 1 F PP)
    (hFL : MemLp (Sp F) 2 mm) (hFm : AEStronglyMeasurable F mm) {a b : X → ℝ} (ha : Tst PP a) (hb : Tst PP b) :
    ∃ k ∈ H PP mm, ∀ᵐ x ∂mm, k x =
      !₂[Real.cos (F x - x.1 * h x 2) * J a x 0 - Real.sin (F x - x.1 * h x 2) * J b x 0
          - (fderiv ℝ F x (1,0) - h x 0) * (Real.sin (F x - x.1 * h x 2) * a x + Real.cos (F x - x.1 * h x 2) * b x),
         Real.cos (F x - x.1 * h x 2) * J a x 1 - Real.sin (F x - x.1 * h x 2) * J b x 1
          - (fderiv ℝ F x (0,1) - h x 1) * (Real.sin (F x - x.1 * h x 2) * a x + Real.cos (F x - x.1 * h x 2) * b x),
         (Real.cos (F x - x.1 * h x 2) * a x - Real.sin (F x - x.1 * h x 2) * b x) / x.1] := by
  obtain ⟨φ, G, hφ, hGe, hGl, hae⟩ := exists_seq hh
  have hhm := Lp.aestronglyMeasurable h
  obtain ⟨Ca, hCa⟩ := ha.2.1.exists_bound_of_continuous ha.1.continuous
  obtain ⟨Cb, hCb⟩ := hb.2.1.exists_bound_of_continuous hb.1.continuous
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hJa := J_memLp ha PP_pos mm
  have hJb := J_memLp hb PP_pos mm
  -- general vector field with parameter `f` and slopes `p0 p1`
  let V : X → ℝ → ℝ → ℝ → E := fun x f p0 p1 =>
    !₂[Real.cos f * J a x 0 - Real.sin f * J b x 0 - p0 * (Real.sin f * a x + Real.cos f * b x),
       Real.cos f * J a x 1 - Real.sin f * J b x 1 - p1 * (Real.sin f * a x + Real.cos f * b x),
       (Real.cos f * a x - Real.sin f * b x) / x.1]
  have hfm : AEStronglyMeasurable (fun x => F x - x.1 * h x 2) mm :=
    hFm.sub (measurable_fst.aestronglyMeasurable.mul (comp_meas hhm 2))
  have hVm : ∀ {f p0 p1 : X → ℝ}, AEStronglyMeasurable f mm → AEStronglyMeasurable p0 mm → AEStronglyMeasurable p1 mm →
      AEStronglyMeasurable (fun x => V x (f x) (p0 x) (p1 x)) mm := by
    intro f p0 p1 hf h0 h1
    have hc := Real.continuous_cos.comp_aestronglyMeasurable hf
    have hs := Real.continuous_sin.comp_aestronglyMeasurable hf
    have am := ha.1.continuous.aestronglyMeasurable (μ := mm)
    have bm := hb.1.continuous.aestronglyMeasurable (μ := mm)
    refine vec_meas ?_ ?_ ?_
    · exact ((hc.mul (comp_meas hJa.1 0)).sub (hs.mul (comp_meas hJb.1 0))).sub (h0.mul ((hs.mul am).add (hc.mul bm)))
    · exact ((hc.mul (comp_meas hJa.1 1)).sub (hs.mul (comp_meas hJb.1 1))).sub (h1.mul ((hs.mul am).add (hc.mul bm)))
    · exact ((hc.mul am).sub (hs.mul bm)).div₀ measurable_fst.aestronglyMeasurable
  have hp0 : MemLp (fun x => fderiv ℝ F x (1,0) - h x 0) 2 mm := by
    have := hFL.sub (Lp.memLp h)
    exact this.of_le (comp_meas this.1 0) (Eventually.of_forall fun x => E_comp_le ((Sp F - ⇑h) x) 0)
  have hp1 : MemLp (fun x => fderiv ℝ F x (0,1) - h x 1) 2 mm := by
    have := hFL.sub (Lp.memLp h)
    exact this.of_le (comp_meas this.1 1) (Eventually.of_forall fun x => E_comp_le ((Sp F - ⇑h) x) 1)
  -- difference estimate
  have hdiff : ∀ x ∈ PP, ∀ f f' p0 p1 p0' p1' : ℝ, ‖V x f p0 p1 - V x f' p0' p1'‖ ≤
      (Ca + Cb) * (|p0 - p0'| + |p1 - p1'|) + (|Real.cos f - Real.cos f'| + |Real.sin f - Real.sin f'|) *
        (3 * (‖J a x‖ + ‖J b x‖) + (Ca + Cb) * (|p0'| + |p1'|)) := by
    intro x hx f f' p0 p1 p0' p1'
    have hx1 := PP_pos x hx
    have A : |a x| ≤ Ca := hCa x
    have B : |b x| ≤ Cb := hCb x
    set c := Real.cos f; set s := Real.sin f; set c' := Real.cos f'; set s' := Real.sin f'
    have hc1 : |c| ≤ 1 := Real.abs_cos_le_one f
    have hs1 : |s| ≤ 1 := Real.abs_sin_le_one f
    set δ := |c - c'| + |s - s'|
    have d1 : |c - c'| ≤ δ := le_add_of_nonneg_right (abs_nonneg _)
    have d2 : |s - s'| ≤ δ := le_add_of_nonneg_left (abs_nonneg _)
    have hδ : 0 ≤ δ := by positivity
    have Q : ∀ u w u' : ℝ, |u| ≤ ‖J a x‖ → |w| ≤ ‖J b x‖ → |(c * u - s * w) - (c' * u - s' * w)| ≤ δ * (‖J a x‖ + ‖J b x‖) := by
      intro u w _ hu hw
      rw [show (c * u - s * w) - (c' * u - s' * w) = (c - c') * u + -((s - s') * w) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul d1 hu (abs_nonneg _) hδ) (mul_le_mul d2 hw (abs_nonneg _) hδ)
    have P : ∀ p p' : ℝ, |p * (s * a x + c * b x) - p' * (s' * a x + c' * b x)| ≤ (Ca + Cb) * |p - p'| + δ * ((Ca + Cb) * |p'|) := by
      intro p p'
      rw [show p * (s * a x + c * b x) - p' * (s' * a x + c' * b x) =
        (p - p') * (s * a x + c * b x) + p' * ((s - s') * a x + (c - c') * b x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 : |s * a x + c * b x| ≤ Ca + Cb := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hs1).trans A) ((mul_le_of_le_one_left (abs_nonneg _) hc1).trans B)
      have t2 : |(s - s') * a x + (c - c') * b x| ≤ δ * (Ca + Cb) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, mul_add]
        exact add_le_add (mul_le_mul d2 A (abs_nonneg _) hδ) (mul_le_mul d1 B (abs_nonneg _) hδ)
      have := mul_le_mul_of_nonneg_left t1 (abs_nonneg (p - p'))
      have := mul_le_mul_of_nonneg_left t2 (abs_nonneg p')
      nlinarith
    refine (E_norm_le _).trans ?_
    have e0 : |(V x f p0 p1 - V x f' p0' p1') 0| ≤ δ * (‖J a x‖ + ‖J b x‖) + ((Ca + Cb) * |p0 - p0'| + δ * ((Ca + Cb) * |p0'|)) := by
      have : (V x f p0 p1 - V x f' p0' p1') 0 = ((c * J a x 0 - s * J b x 0) - (c' * J a x 0 - s' * J b x 0)) -
        (p0 * (s * a x + c * b x) - p0' * (s' * a x + c' * b x)) := by
        change (c * J a x 0 - s * J b x 0 - p0 * (s * a x + c * b x)) - (c' * J a x 0 - s' * J b x 0 - p0' * (s' * a x + c' * b x)) = _
        ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add (Q _ _ 0 (E_comp_le _ 0) (E_comp_le _ 0)) (P _ _))
    have e1 : |(V x f p0 p1 - V x f' p0' p1') 1| ≤ δ * (‖J a x‖ + ‖J b x‖) + ((Ca + Cb) * |p1 - p1'| + δ * ((Ca + Cb) * |p1'|)) := by
      have : (V x f p0 p1 - V x f' p0' p1') 1 = ((c * J a x 1 - s * J b x 1) - (c' * J a x 1 - s' * J b x 1)) -
        (p1 * (s * a x + c * b x) - p1' * (s' * a x + c' * b x)) := by
        change (c * J a x 1 - s * J b x 1 - p1 * (s * a x + c * b x)) - (c' * J a x 1 - s' * J b x 1 - p1' * (s' * a x + c' * b x)) = _
        ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add (Q _ _ 0 (E_comp_le _ 1) (E_comp_le _ 1)) (P _ _))
    have e2 : |(V x f p0 p1 - V x f' p0' p1') 2| ≤ δ * (‖J a x‖ + ‖J b x‖) := by
      have : (V x f p0 p1 - V x f' p0' p1') 2 = (c * J a x 2 - s * J b x 2) - (c' * J a x 2 - s' * J b x 2) := by
        change (c * a x - s * b x) / x.1 - (c' * a x - s' * b x) / x.1 =
          (c * (a x / x.1) - s * (b x / x.1)) - (c' * (a x / x.1) - s' * (b x / x.1))
        ring
      rw [this]
      exact Q _ _ 0 (E_comp_le _ 2) (E_comp_le _ 2)
    calc _ ≤ _ := add_le_add (add_le_add e0 e1) e2
      _ = _ := by ring
  have hV0 : ∀ x ∈ PP, V x 0 0 0 = !₂[J a x 0, J a x 1, J a x 2] := by
    intro x _; ext i; fin_cases i <;> simp [V, J]
  -- the limit field is in L²
  have hD0 : MemLp (fun x => 2 * (3 * (‖J a x‖ + ‖J b x‖) + (Ca + Cb) * (|fderiv ℝ F x (1,0) - h x 0| + |fderiv ℝ F x (0,1) - h x 1|))) 2 mm :=
    (((hJa.norm.add hJb.norm).const_mul 3).add ((hp0.norm.add hp1.norm).const_mul (Ca + Cb))).const_mul 2
  have hVL : MemLp (fun x => V x (F x - x.1 * h x 2) (fderiv ℝ F x (1,0) - h x 0) (fderiv ℝ F x (0,1) - h x 1)) 2 mm := by
    have hz : MemLp (fun x => V x 0 0 0) 2 mm := by
      refine hJa.of_le (hVm (f := fun _ => 0) (p0 := fun _ => 0) (p1 := fun _ => 0) aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const) ?_
      filter_upwards [mm_ae] with x hx
      rw [hV0 x hx]
      refine le_of_eq (congrArg norm ?_)
      ext i; fin_cases i <;> rfl
    have hd : MemLp (fun x => V x (F x - x.1 * h x 2) (fderiv ℝ F x (1,0) - h x 0) (fderiv ℝ F x (0,1) - h x 1) - V x 0 0 0) 2 mm := by
      refine MemLp.of_le (g := fun x => (Ca + Cb) * (|fderiv ℝ F x (1,0) - h x 0| + |fderiv ℝ F x (0,1) - h x 1|) + 4 * (3 * (‖J a x‖ + ‖J b x‖)))
        (((hp0.norm.add hp1.norm).const_mul (Ca + Cb)).add (((hJa.norm.add hJb.norm).const_mul 3).const_mul 4))
        ((hVm hfm hp0.1 hp1.1).sub hz.1) ?_
      filter_upwards [mm_ae] with x hx
      refine (hdiff x hx _ _ _ _ _ _).trans ((le_abs_self _).trans' ?_)
      simp only [sub_zero, abs_zero, add_zero, mul_zero]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have r1 := Real.abs_cos_le_one (F x - x.1 * h x 2)
      have r2 := Real.abs_sin_le_one (F x - x.1 * h x 2)
      have := abs_sub (Real.cos (F x - x.1 * h x 2)) (Real.cos 0)
      have := abs_sub (Real.sin (F x - x.1 * h x 2)) (Real.sin 0)
      simp only [Real.cos_zero, Real.sin_zero, abs_one, abs_zero, sub_zero] at *
      linarith
    have := hd.add hz
    refine this.congr_norm (hVm hfm hp0.1 hp1.1) (Eventually.of_forall fun x => by simp)
  refine ⟨hVL.toLp _, ?_, hVL.coeFn_toLp⟩
  have hg : ∀ n, ContDiffOn ℝ 1 (fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) PP := fun n =>
    ((Real.contDiff_cos.comp_contDiffOn (hF.sub (hφ n).1.contDiffOn)).mul ha.1.contDiffOn).sub
      ((Real.contDiff_sin.comp_contDiffOn (hF.sub (hφ n).1.contDiffOn)).mul hb.1.contDiffOn)
  -- a test function dominating the supports
  have hT : ∀ n, Tst PP (PP.indicator fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) ∧
      ∀ x ∈ PP, PP.indicator (fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) x =
        Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x ∧
        fderiv ℝ (PP.indicator fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) x =
        fderiv ℝ (fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) x := by
    intro n
    have q1 := tst_comp PP_open ha (g := fun x => Real.cos (F x - φ n x) * a x)
      ((Real.contDiff_cos.comp_contDiffOn (hF.sub (hφ n).1.contDiffOn)).mul ha.1.contDiffOn) (fun x _ h0 => by simp [h0])
    have q2 := tst_comp PP_open hb (g := fun x => -1 * (Real.sin (F x - φ n x) * b x))
      (contDiffOn_const.mul ((Real.contDiff_sin.comp_contDiffOn (hF.sub (hφ n).1.contDiffOn)).mul hb.1.contDiffOn)) (fun x _ h0 => by simp [h0])
    have e : (PP.indicator fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) =
        PP.indicator (fun x => Real.cos (F x - φ n x) * a x) + PP.indicator (fun x => -1 * (Real.sin (F x - φ n x) * b x)) := by
      ext x; by_cases hx : x ∈ PP
      · simp only [indicator_of_mem hx, Pi.add_apply]; ring
      · simp only [indicator_of_notMem hx, Pi.add_apply]; ring
    refine ⟨by rw [e]; exact q1.1.add q2.1, fun x hx => ⟨indicator_of_mem hx _, Filter.EventuallyEq.fderiv_eq ?_⟩⟩
    filter_upwards [PP_open.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hU := fun n => J_memLp (hT n).1 PP_pos mm
  have hJn : ∀ n, ∀ x ∈ PP, J (PP.indicator fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) x =
      V x (F x - φ n x) (fderiv ℝ F x (1,0) - J (φ n) x 0) (fderiv ℝ F x (0,1) - J (φ n) x 1) := by
    intro n x hx
    obtain ⟨v1, v2⟩ := (hT n).2 x hx
    have dF := (cdAt' hF hx).hasFDerivAt
    have dφ := ((hφ n).1.differentiable one_ne_zero x).hasFDerivAt
    have da := (ha.1.differentiable one_ne_zero x).hasFDerivAt
    have db := (hb.1.differentiable one_ne_zero x).hasFDerivAt
    have dd := (((dF.sub dφ).cos.mul da).sub ((dF.sub dφ).sin.mul db)).fderiv
    have dd' : fderiv ℝ (fun x => Real.cos (F x - φ n x) * a x - Real.sin (F x - φ n x) * b x) x = _ := dd
    unfold J
    rw [v1, v2, dd']
    ext i
    fin_cases i
    · simp [V, J]; ring
    · simp [V, J]; ring
    · simp [V]
  have hcl := mem_closure_of (A := (S PP mm : Set (Lp E 2 mm))) (k := hVL.toLp _) (U := fun n => (hU n).toLp _) (M := 2 * (Ca + Cb))
    (r := fun n x => (|Real.cos (F x - φ n x) - Real.cos (F x - x.1 * h x 2)| + |Real.sin (F x - φ n x) - Real.sin (F x - x.1 * h x 2)|) *
        (3 * (‖J a x‖ + ‖J b x‖) + (Ca + Cb) * (|fderiv ℝ F x (1,0) - h x 0| + |fderiv ℝ F x (0,1) - h x 1|)))
    (D := fun x => 2 * (2 * (3 * (‖J a x‖ + ‖J b x‖) + (Ca + Cb) * (|fderiv ℝ F x (1,0) - h x 0| + |fderiv ℝ F x (0,1) - h x 1|))))
    hGl ?_ (by positivity) (hD0.const_mul 2) ?_ ?_ ?_ ?_
  · exact hcl
  · intro n; exact ⟨_, (hT n).1, (hU n).coeFn_toLp⟩
  · intro n
    have g1 : AEStronglyMeasurable (fun x => F x - φ n x) mm := hFm.sub (hφ n).1.continuous.aestronglyMeasurable
    refine AEStronglyMeasurable.mul (((Real.continuous_cos.comp_aestronglyMeasurable g1).sub (Real.continuous_cos.comp_aestronglyMeasurable hfm)).norm.add
      ((Real.continuous_sin.comp_aestronglyMeasurable g1).sub (Real.continuous_sin.comp_aestronglyMeasurable hfm)).norm) ?_
    exact (((hJa.norm.add hJb.norm).const_mul 3).add ((hp0.norm.add hp1.norm).const_mul (Ca + Cb))).1
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have t : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |u - v| ≤ 2 := fun u v hu hv => (abs_sub _ _).trans (by linarith)
    linarith [t _ _ (Real.abs_cos_le_one (F x - φ n x)) (Real.abs_cos_le_one (F x - x.1 * h x 2)),
      t _ _ (Real.abs_sin_le_one (F x - φ n x)) (Real.abs_sin_le_one (F x - x.1 * h x 2))]
  · filter_upwards [hae, mm_ae] with x hx hxP
    have hx1 := (PP_pos x hxP).ne'
    have h2 : Tendsto (fun n => F x - φ n x) atTop (𝓝 (F x - x.1 * h x 2)) := by
      have := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).tendsto _).comp hx
      refine ((this.const_mul x.1).const_sub (F x)).congr fun n => ?_
      simp [J]; field_simp
    have h3 := (((Real.continuous_cos.tendsto _).comp h2).sub_const (Real.cos (F x - x.1 * h x 2))).abs
    have h4 := (((Real.continuous_sin.tendsto _).comp h2).sub_const (Real.sin (F x - x.1 * h x 2))).abs
    have h5 := (h3.add h4).mul_const (3 * (‖J a x‖ + ‖J b x‖) + (Ca + Cb) * (|fderiv ℝ F x (1,0) - h x 0| + |fderiv ℝ F x (0,1) - h x 1|))
    simpa [Function.comp_def] using h5
  · intro n
    filter_upwards [(hU n).coeFn_toLp, hVL.coeFn_toLp, hGe n, mm_ae] with x e1 e2 e3 hx
    rw [e1, e2, e3, hJn n x hx]
    refine (hdiff x hx _ _ _ _ _ _).trans ?_
    refine add_le_add ?_ (le_abs_self _)
    have t0 := E_comp_le (J (φ n) x - h x) 0
    have t1 := E_comp_le (J (φ n) x - h x) 1
    simp only [PiLp.sub_apply] at t0 t1
    rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, abs_sub_comm (h x 0), abs_sub_comm (h x 1)]
    have : 0 ≤ Ca + Cb := by positivity
    nlinarith
end HM
end HMKsec

section HMHsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

noncomputable def SS (d : ℝ) (x : X) : ℝ := Real.arctan ((x.2 + d) / x.1) + Real.arctan ((d - x.2) / x.1)
noncomputable def g0 (m L d : ℝ) (x : X) : ℝ := min (SS d x) (Real.pi - Fm m L d x) / x.1 + 4 * m

theorem Fp_eq (m d : ℝ) (x : X) : Fp m d x = SS d x + 2 * Real.arctan (2 * m * x.1) := rfl

theorem SS_pos {d : ℝ} (hd : 0 < d) {x : X} (hx : x ∈ PP) : 0 < SS d x := by
  have hx1 := PP_pos x hx
  have : Real.arctan (-((d - x.2) / x.1)) < Real.arctan ((x.2 + d) / x.1) := by
    refine Real.arctan_strictMono ?_
    rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hx1
  rw [Real.arctan_neg] at this
  unfold SS; linarith
theorem SS_lt (d : ℝ) (x : X) : SS d x < Real.pi := by
  unfold SS; linarith [Real.arctan_lt_pi_div_two ((x.2 + d) / x.1), Real.arctan_lt_pi_div_two ((d - x.2) / x.1)]

theorem SS_trig {d : ℝ} {x : X} (hx : x ∈ PP) :
    Real.sin (SS d x)^2 = x.1^2 * (4 * d^2 / ((x.1^2 + (x.2 + d)^2) * (x.1^2 + (d - x.2)^2))) ∧
    (Real.cos (SS d x) < 0 → x.1^2 < d^2 - x.2^2) := by
  have hx1 := PP_pos x hx
  unfold SS
  set u := (x.2 + d) / x.1 with hu
  set v := (d - x.2) / x.1 with hv
  have hU : (0:ℝ) < 1 + u^2 := by positivity
  have hVV : (0:ℝ) < 1 + v^2 := by positivity
  have eu : x.2 + d = u * x.1 := by rw [hu]; field_simp
  have ev : d - x.2 = v * x.1 := by rw [hv]; field_simp
  have e2d : 2 * d = (u + v) * x.1 := by linarith
  constructor
  · rw [Real.sin_add, Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
    have h1 := Real.sq_sqrt hU.le
    have h2 := Real.sq_sqrt hVV.le
    have a1 : √(1 + u^2) ≠ 0 := by positivity
    have a2 : √(1 + v^2) ≠ 0 := by positivity
    have : (u / √(1 + u^2) * (1 / √(1 + v^2)) + 1 / √(1 + u^2) * (v / √(1 + v^2)))^2 =
        (u + v)^2 / (√(1 + u^2)^2 * √(1 + v^2)^2) := by field_simp
    rw [this, h1, h2, show 4 * d^2 = (2 * d)^2 by ring, e2d, eu, ev]
    field_simp
  · intro h
    rw [Real.cos_add, Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan] at h
    have : 1 / √(1 + u^2) * (1 / √(1 + v^2)) - u / √(1 + u^2) * (v / √(1 + v^2)) = (1 - u * v) / (√(1 + u^2) * √(1 + v^2)) := by ring
    rw [this, div_neg_iff] at h
    have h3 : 0 < √(1 + u^2) * √(1 + v^2) := by positivity
    have h4 : 1 < u * v := by
      rcases h with h | h
      · linarith [h.2]
      · linarith [h.1]
    have : d^2 - x.2^2 = u * v * x.1^2 := by
      rw [show d^2 - x.2^2 = (x.2 + d) * (d - x.2) by ring, eu, ev]; ring
    rw [this]; nlinarith [pow_pos hx1 2]

section
variable {m d L : ℝ}

theorem qq_nonneg (hm : 0 < m) (hL : 0 ≤ L) {x : X} (hx : x ∈ PP) : 0 ≤ qq m L d x := by
  have hx1 := PP_pos x hx
  have : 0 ≤ l0 L d x.2 := by unfold l0 pz; positivity
  unfold qq; positivity
theorem Fm_nonneg (hm : 0 < m) (hL : 0 ≤ L) {x : X} (hx : x ∈ PP) : 0 ≤ Fm m L d x := by
  have := (Real.arctan_nonneg).2 (qq_nonneg (d := d) hm hL hx); unfold Fm; linarith
theorem Fm_lt (x : X) : Fm m L d x < Real.pi := by
  unfold Fm; linarith [Real.arctan_lt_pi_div_two (qq m L d x)]

theorem Fm_le_Fp (hm : 0 < m) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/2) {x : X} (hx : x ∈ PP) :
    Fm m L d x ≤ Fp m d x := by
  have hx1 := PP_pos x hx
  have hx2 : x.1 < 1 := hx.1.2
  have hl : 0 ≤ l0 L d x.2 := by unfold l0 pz; positivity
  have h1 : qq m L d x ≤ l0 L d x.2 / x.1 + 2 * m * x.1 := by unfold qq; nlinarith [mul_pos hm hx1]
  have h2 := Real.arctan_mono h1
  have h3 := atan_add_le (x := l0 L d x.2 / x.1) (y := 2 * m * x.1) (by positivity) (by positivity)
  have h4 : 2 * Real.arctan (l0 L d x.2 / x.1) ≤ SS d x := by
    by_cases hz : d^2 - x.2^2 ≤ 0
    · have : l0 L d x.2 = 0 := by unfold l0 pz; rw [max_eq_right hz]; ring
      rw [this]; simpa using (SS_pos hd hx).le
    · push_neg at hz
      have hz' := abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith : x.2^2 < d^2) hd.le)
      have hp1 : d^2 - x.2^2 ≤ 1 := by nlinarith [sq_nonneg x.2]
      have e : l0 L d x.2 ≤ d^2 - x.2^2 := by
        unfold l0 pz; rw [max_eq_left hz.le]
        have : (d^2 - x.2^2)^3 ≤ d^2 - x.2^2 := by
          calc (d^2 - x.2^2)^3 ≤ (d^2 - x.2^2)^1 := pow_le_pow_of_le_one hz.le hp1 (by norm_num)
            _ = _ := pow_one _
        have h0 : 0 ≤ (d^2 - x.2^2)^3 := by positivity
        nlinarith
      have a1 : l0 L d x.2 ≤ x.2 + d := by nlinarith
      have a2 : l0 L d x.2 ≤ d - x.2 := by nlinarith
      have b1 := Real.arctan_mono (div_le_div_of_nonneg_right a1 hx1.le)
      have b2 := Real.arctan_mono (div_le_div_of_nonneg_right a2 hx1.le)
      unfold SS; linarith
  rw [Fp_eq]; unfold Fm; linarith

theorem Fp_le (hm : 0 < m) {x : X} (hx : x ∈ PP) : SS d x ≤ Fp m d x ∧ Fp m d x ≤ SS d x + 4 * m * x.1 := by
  have hx1 := PP_pos x hx
  have h1 := atan_le (t := 2 * m * x.1) (by positivity)
  have h2 := (Real.arctan_nonneg).2 (by positivity : 0 ≤ 2 * m * x.1)
  rw [Fp_eq]; constructor <;> linarith

/-- pointwise control by `r g0` -/
theorem g0_props (hm : 0 < m) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/2) {x : X} (hx : x ∈ PP) :
    4 * m ≤ g0 m L d x ∧ (Fp m d x - Fm m L d x) / x.1 ≤ g0 m L d x ∧
    ∀ s, Fm m L d x ≤ s → s ≤ Fp m d x → |Real.sin s| / x.1 ≤ g0 m L d x := by
  have hx1 := PP_pos x hx
  obtain ⟨p1, p2⟩ := Fp_le (d := d) hm hx
  have f0 := Fm_nonneg (d := d) hm hL0 hx
  have f1 := Fm_lt (m := m) (L := L) (d := d) x
  have s0 := SS_pos hd hx
  have s1 := SS_lt d x
  have key : ∀ y, y ≤ SS d x + 4 * m * x.1 → y ≤ Real.pi - Fm m L d x + 4 * m * x.1 → y / x.1 ≤ g0 m L d x := by
    intro y h1 h2
    unfold g0
    rw [div_le_iff₀ hx1, add_mul, div_mul_cancel₀ _ hx1.ne']
    rcases min_choice (SS d x) (Real.pi - Fm m L d x) with h | h <;> rw [h] <;> linarith
  have hmin : 0 ≤ min (SS d x) (Real.pi - Fm m L d x) := le_min s0.le (by linarith)
  have hmx : 0 < m * x.1 := by positivity
  refine ⟨?_, key _ (by linarith) (by linarith), fun s h1 h2 => key _ ?_ ?_⟩
  · unfold g0; linarith [div_nonneg hmin hx1.le]
  · have := Real.abs_sin_le_abs (x := s); rw [abs_of_nonneg (by linarith : 0 ≤ s)] at this; linarith
  · have h3 := Real.abs_sin_le_abs (x := Real.pi - s)
    rw [Real.sin_pi_sub] at h3
    refine h3.trans (abs_le.2 ⟨by linarith, by linarith⟩)

noncomputable def KK (L : ℝ) : ℝ := 8 + 16 * L ^ (-(1/8) : ℝ)
noncomputable def BB (m L d : ℝ) (x : X) : ℝ := 2 * (KK L * d ^ (1/16 : ℝ) * Psi d x) + 32 * m^2

theorem min_bound (hm : 0 < m) (hL0 : 0 < L) (hd : 0 < d) {x : X} (hx : x ∈ PP) (h1 : x.2 ≠ d) (h2 : x.2 ≠ -d) :
    (min (SS d x) (Real.pi - Fm m L d x))^2 / x.1 ≤ KK L * d ^ (1/16 : ℝ) * Psi d x := by
  have hx1 := PP_pos x hx
  have hPsi : 0 ≤ Psi d x := by unfold Psi; positivity
  have hL8 : 0 ≤ L ^ (-(1/8) : ℝ) := by positivity
  have hd16 : 0 ≤ d ^ (1/16 : ℝ) := by positivity
  have s0 := SS_pos hd hx
  have f1 := Fm_lt (m := m) (L := L) (d := d) x
  set M := min (SS d x) (Real.pi - Fm m L d x)
  have hM0 : 0 ≤ M := le_min s0.le (by linarith)
  obtain ⟨t1, t2⟩ := SS_trig (d := d) hx
  by_cases hS : SS d x ≤ Real.pi / 2
  · have h3 := Real.mul_le_sin s0.le hS
    have hpi := Real.pi_pos
    have h4 : SS d x ≤ 2 * Real.sin (SS d x) := by
      have : SS d x = Real.pi / 2 * (2 / Real.pi * SS d x) := by field_simp
      have h5 : 0 ≤ 2 / Real.pi * SS d x := by positivity
      have := Real.pi_le_four
      nlinarith
    have h5 : M^2 ≤ 4 * Real.sin (SS d x)^2 := by
      have : M ≤ 2 * Real.sin (SS d x) := (min_le_left _ _).trans h4
      nlinarith
    have c1 := C1 hd hx h1 h2
    calc M^2 / x.1 ≤ 4 * Real.sin (SS d x)^2 / x.1 := by gcongr
      _ = 4 * (x.1 * (4 * d^2 / ((x.1^2 + (x.2 + d)^2) * (x.1^2 + (d - x.2)^2)))) := by
          rw [t1]; field_simp
      _ ≤ 4 * (2 * d ^ (1/16 : ℝ) * Psi d x) := by linarith
      _ ≤ _ := by unfold KK; nlinarith [mul_nonneg (mul_nonneg hL8 hd16) hPsi]
  · push_neg at hS
    have hc : Real.cos (SS d x) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hS (by linarith [SS_lt d x, Real.pi_pos])
    have hp := t2 hc
    have hq : L * (d^2 - x.2^2)^3 / x.1 ≤ qq m L d x := by
      have : l0 L d x.2 = L * (d^2 - x.2^2)^3 := by
        unfold l0 pz; rw [max_eq_left (by nlinarith [sq_nonneg x.1])]
      unfold qq; rw [this]
      have : 0 ≤ m * x.1 + m * x.1^2 := by positivity
      linarith
    have := C2 hd hL0 hx1 hx.1.2 hp (s := M) hM0 hq (min_le_right _ _)
    refine this.trans ?_
    unfold KK; nlinarith [mul_nonneg hd16 hPsi]

theorem BB_int (hd : 0 < d) (hd1 : d ≤ 1/2) : IntegrableOn (BB m L d) PP ∧
    ∫ x in PP, BB m L d x ≤ 2 * (|KK L| * d ^ (1/16 : ℝ) * (R0 * (2 * G0))) + 64 * m^2 := by
  obtain ⟨a, b⟩ := Psi_int (d := d) (by rw [abs_of_pos hd]; linarith)
  have hv : volume PP = 2 := by
    rw [PP, Measure.volume_eq_prod, Measure.prod_prod]; simp; norm_num
  have i1 := (a.const_mul (KK L * d ^ (1/16 : ℝ))).const_mul 2
  have i2 : IntegrableOn (fun _ : X => 32 * m^2) PP := integrableOn_const (by rw [hv]; simp)
  refine ⟨i1.add i2, ?_⟩
  unfold BB
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, setIntegral_const, measureReal_def, hv]
  have h0 : 0 ≤ ∫ x in PP, Psi d x := setIntegral_nonneg PP_open.measurableSet fun x hx => by
    have := PP_pos x hx; unfold Psi; positivity
  have h1 : KK L * d ^ (1/16 : ℝ) * ∫ x in PP, Psi d x ≤ |KK L| * d ^ (1/16 : ℝ) * (R0 * (2 * G0)) := by
    have : KK L * d ^ (1/16 : ℝ) ≤ |KK L| * d ^ (1/16 : ℝ) := by gcongr; exact le_abs_self _
    exact mul_le_mul this b h0 (by positivity)
  have : (2 : ℝ≥0∞).toReal • (32 * m^2) = 64 * m^2 := by simp; ring
  rw [this]; linarith

theorem g0_L2 (hm : 0 < m) (hL0 : 0 < L) (hd : 0 < d) (hd1 : d ≤ 1/2) :
    MemLp (g0 m L d) 2 mm ∧ ∫ x, g0 m L d x ^ 2 ∂mm ≤ ∫ x in PP, BB m L d x := by
  have hr : ∀ x ∈ PP, (x.1:ℝ) ≠ 0 := fun x hx => (PP_pos x hx).ne'
  refine L2maj ?_ (BB_int hd hd1).1 ?_
  · have h1 : ContinuousOn (SS d) PP := by
      unfold SS
      exact (Real.continuous_arctan.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) hr)).add
        (Real.continuous_arctan.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) hr))
    unfold g0
    exact ((h1.inf (continuousOn_const.sub (Fm_cd m L d).continuousOn)).div (by fun_prop) hr).add continuousOn_const
  · filter_upwards [ae_ne d, ae_ne (-d), ae_restrict_mem PP_open.measurableSet] with x h1 h2 hx
    have hx1 := PP_pos x hx
    have h := min_bound (L := L) hm hL0 hd hx h1 h2
    unfold g0 BB
    set M := min (SS d x) (Real.pi - Fm m L d x)
    have e : M^2 / x.1 = x.1 * (M / x.1)^2 := by field_simp
    rw [e] at h
    have h3 : (M / x.1 + 4 * m)^2 ≤ 2 * (M / x.1)^2 + 32 * m^2 := by nlinarith [sq_nonneg (M / x.1 - 4 * m)]
    have h4 := mul_le_mul_of_nonneg_left h3 hx1.le
    have h5 : x.1 * (32 * m^2) ≤ 32 * m^2 := mul_le_of_le_one_left (by positivity) hx.1.2.le
    linarith

end
end HM
end HMHsec

section HMH2sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM
section
variable {m d L : ℝ}

theorem dFp_L2 (hm : 0 < m) (hL0 : 0 < L) (hd : 0 < d) (hd1 : d ≤ 1/2) :
    (MemLp (fun x => fderiv ℝ (Fp m d) x (1,0)) 2 mm ∧ ∫ x, fderiv ℝ (Fp m d) x (1,0) ^ 2 ∂mm ≤ ∫ x in PP, BB m L d x) ∧
    (MemLp (fun x => fderiv ℝ (Fp m d) x (0,1)) 2 mm ∧ ∫ x, fderiv ℝ (Fp m d) x (0,1) ^ 2 ∂mm ≤ ∫ x in PP, BB m L d x) := by
  have hc : ∀ v, ContinuousOn (fun x => fderiv ℝ (Fp m d) x v) PP := fun v =>
    ((Fp_cd m d (n := 1)).continuousOn_fderiv_of_isOpen PP_open le_rfl).clm_apply continuousOn_const
  have hL8 : 0 ≤ L ^ (-(1/8) : ℝ) := by positivity
  have hd16 : 0 ≤ d ^ (1/16 : ℝ) := by positivity
  have main : ∀ x ∈ PP, x.2 ≠ d → x.2 ≠ -d →
      x.1 * fderiv ℝ (Fp m d) x (1,0) ^ 2 ≤ BB m L d x ∧ x.1 * fderiv ℝ (Fp m d) x (0,1) ^ 2 ≤ BB m L d x := by
    intro x hx h1 h2
    have hx1 := PP_pos x hx
    have hPsi : 0 ≤ Psi d x := by unfold Psi; positivity
    have c1 := C1 hd hx h1 h2
    rw [Fp_d1 m d hx, Fp_d2 m d hx]
    set A := x.1^2 + (x.2 + d)^2 with hA
    set B := x.1^2 + (d - x.2)^2 with hB
    have hA0 : 0 < A := by positivity
    have hB0 : 0 < B := by positivity
    have id1 : (-(x.2 + d) / A - (d - x.2) / B)^2 + (x.1 / A - x.1 / B)^2 = 4 * d^2 / (A * B) := by
      have : (-(x.2 + d) / A - (d - x.2) / B)^2 + (x.1 / A - x.1 / B)^2 =
        (A * B^2 + B * A^2 + 2 * ((x.2 + d) * (d - x.2) - x.1^2) * (A * B)) / (A * B)^2 := by
        field_simp
        rw [hA, hB]; ring
      rw [this, div_eq_div_iff (by positivity) (by positivity)]
      rw [hA, hB]; ring
    set p := -(x.2 + d) / A - (d - x.2) / B
    set q := x.1 / A - x.1 / B
    set e := 4 * m / (1 + (2 * m * x.1)^2) with he
    have he0 : 0 ≤ e := by positivity
    have he1 : e ≤ 4 * m := div_le_self (by positivity) (by nlinarith [sq_nonneg (2 * m * x.1)])
    have hY : x.1 * (p^2 + q^2) ≤ KK L * d ^ (1/16 : ℝ) * Psi d x := by
      rw [id1]; refine c1.trans ?_
      unfold KK; nlinarith [mul_nonneg (mul_nonneg hL8 hd16) hPsi, mul_nonneg hd16 hPsi]
    have hq0 : 0 ≤ x.1 * q^2 := by positivity
    have hp0 : 0 ≤ x.1 * p^2 := by positivity
    have he2 : e^2 ≤ 16 * m^2 := by nlinarith
    have he3 : x.1 * e^2 ≤ 16 * m^2 := (mul_le_of_le_one_left (sq_nonneg _) hx.1.2.le).trans he2
    unfold BB
    constructor
    · have : (p + e)^2 ≤ 2 * p^2 + 2 * e^2 := by nlinarith [sq_nonneg (p - e)]
      have := mul_le_mul_of_nonneg_left this hx1.le
      nlinarith
    · nlinarith [sq_nonneg m]
  constructor
  · refine L2maj (hc _) (BB_int hd hd1).1 ?_
    filter_upwards [ae_ne d, ae_ne (-d), ae_restrict_mem PP_open.measurableSet] with x h1 h2 hx
    exact (main x hx h1 h2).1
  · refine L2maj (hc _) (BB_int hd hd1).1 ?_
    filter_upwards [ae_ne d, ae_ne (-d), ae_restrict_mem PP_open.measurableSet] with x h1 h2 hx
    exact (main x hx h1 h2).2

end
end HM
end HMH2sec

section HMH3sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM
section
variable {m d L : ℝ}

theorem dFm_L2 (hm : 0 < m) (hm1 : m ≤ 1/10) (hL : L = m^3/216) (hd : 0 < d) (hd1 : d ≤ 1/2) :
    MemLp (fun x => fderiv ℝ (Fm m L d) x (1,0)) 2 mm ∧ MemLp (fun x => fderiv ℝ (Fm m L d) x (0,1)) 2 mm := by
  have hL0 : 0 < L := by rw [hL]; positivity
  have hL1 : L ≤ 1 := by rw [hL]; nlinarith [pow_le_one₀ (n := 3) hm.le (by linarith : m ≤ 1)]
  have hc : ∀ v, ContinuousOn (fun x => fderiv ℝ (Fm m L d) x v) PP := fun v =>
    ((Fm_cd m L d).continuousOn_fderiv_of_isOpen PP_open le_rfl).clm_apply continuousOn_const
  have hv : volume PP ≠ ⊤ := by
    rw [PP, Measure.volume_eq_prod, Measure.prod_prod]; simp [ENNReal.mul_eq_top]
  constructor
  · refine MemLp.of_le ((g0_L2 (L := L) hm hL0 hd hd1).1.const_mul 2)
      (((hc _).aestronglyMeasurable PP_open.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)) ?_
    filter_upwards [mm_ae] with x hx
    have hx1 := PP_pos x hx
    obtain ⟨a1, _, a3⟩ := g0_props (d := d) hm hL0.le hL1 hd hd1 hx
    have a4 := a3 _ le_rfl (Fm_le_Fp hm hL0.le hL1 hd hd1 hx)
    have hq := qq_nonneg (d := d) hm hL0.le hx
    have hs : Real.sin (Fm m L d x) = 2 * qq m L d x / (1 + qq m L d x^2) := by unfold Fm; exact sin2atan _
    have e1 : fderiv ℝ (Fm m L d) x (1,0) = am m L d x / x.1 := by rw [← Fm_d1 m L d hx]; field_simp
    rw [hs, abs_of_nonneg (by positivity)] at a4
    have hl : 0 ≤ l0 L d x.2 := by unfold l0 pz; positivity
    have b1 : |am m L d x| ≤ 2 * qq m L d x / (1 + qq m L d x^2) + 2 * m * x.1 := by
      unfold am
      set q := qq m L d x with hqd
      have hD : (0:ℝ) < 1 + q^2 := by positivity
      rw [abs_div, abs_of_pos hD]
      have : |2 * (-(l0 L d x.2) / x.1 + m * x.1 + 2 * m * x.1^2)| ≤ 2 * q + 2 * m * x.1^2 := by
        have eq : q = l0 L d x.2 / x.1 + m * x.1 + m * x.1^2 := rfl
        have h0 : 0 ≤ l0 L d x.2 / x.1 := by positivity
        have h1 : 0 ≤ m * x.1 := by positivity
        have h2 : 0 ≤ m * x.1^2 := by positivity
        rw [neg_div, eq, abs_le]; constructor <;> linarith
      calc _ ≤ (2 * q + 2 * m * x.1^2) / (1 + q^2) := by gcongr
        _ = 2 * q / (1 + q^2) + 2 * m * x.1^2 / (1 + q^2) := by ring
        _ ≤ _ := by
          gcongr
          have : 2 * m * x.1^2 / (1 + q^2) ≤ 2 * m * x.1^2 := div_le_self (by positivity) (by nlinarith [sq_nonneg q])
          have : x.1^2 ≤ x.1 := by nlinarith [hx.1.2]
          nlinarith
    rw [e1, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hx1, abs_of_nonneg (by linarith : 0 ≤ 2 * g0 m L d x),
      div_le_iff₀ hx1]
    rw [div_le_iff₀ hx1] at a4
    nlinarith
  · refine (L2maj (B := fun _ => 4 * m) (hc _) (integrableOn_const hv) ?_).1
    filter_upwards [ae_restrict_mem PP_open.measurableSet] with x hx
    have hx1 := PP_pos x hx
    have hq := qq_nonneg (d := d) hm hL0.le hx
    have e1 : fderiv ℝ (Fm m L d) x (0,1) = bm m L d x / x.1 := by rw [← Fm_d2 m L d hx]; field_simp
    have h1 := l1_sq (z := x.2) hm hm1 hL hd (by linarith) (abs_le.2 ⟨hx.2.1.le, hx.2.2.le⟩)
    have hl : l0 L d x.2 ≤ qq m L d x * x.1 := by
      have : qq m L d x * x.1 = l0 L d x.2 + (m * x.1^2 + m * x.1^3) := by unfold qq; field_simp; ring
      rw [this]; have : 0 ≤ m * x.1^2 + m * x.1^3 := by positivity
      linarith
    rw [e1]; unfold bm
    set q := qq m L d x
    have hD : (0:ℝ) < 1 + q^2 := by positivity
    have : x.1 * (2 * l1 L d x.2 / (1 + q^2) / x.1)^2 = 4 * (l1 L d x.2)^2 / (x.1 * (1 + q^2)^2) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    have h2 : q ≤ (1 + q^2)^2 := by nlinarith [sq_nonneg (q - 1), sq_nonneg (q^2)]
    have h3 : (l1 L d x.2)^2 ≤ m * (q * x.1) := h1.trans (mul_le_mul_of_nonneg_left hl hm.le)
    have h4 : m * x.1 * q ≤ m * x.1 * (1 + q^2)^2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
end
end HM
end HMH3sec

section HMPsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

noncomputable def ff (m d : ℝ) (h : Lp E 2 mm) (x : X) : ℝ := Fp m d x - x.1 * h x 2
noncomputable def DD (m d : ℝ) (h : Lp E 2 mm) (x : X) : E :=
  !₂[fderiv ℝ (Fp m d) x (1,0) - h x 0, fderiv ℝ (Fp m d) x (0,1) - h x 1, Real.sin (2 * ff m d h x) / 2 / x.1]

theorem comp_L2 {f : X → E} (hf : MemLp f 2 mm) (i : Fin 3) : MemLp (fun x => f x i) 2 mm :=
  hf.of_le (comp_meas hf.1 i) (Eventually.of_forall fun x => E_comp_le (f x) i)

theorem params {ε : ℝ} (hε : 0 < ε) : ∃ m d L : ℝ, 0 < m ∧ m ≤ 1/10 ∧ L = m^3/216 ∧ 0 < d ∧ d ≤ 1/4 ∧ 0 < L ∧ L ≤ 1 ∧
    13 * (64 * m^2) ≤ ε / 2 ∧ 13 * (2 * (|KK L| * d ^ (1/16 : ℝ) * (R0 * (2 * G0)))) ≤ ε / 2 := by
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1/10 ∧ 13 * (64 * m^2) ≤ ε / 2 := by
    refine ⟨min (1/10) (ε / 200), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1/10) (ε / 200) ≤ 1/10 := min_le_left _ _
    have h2 : min (1/10) (ε / 200) ≤ ε / 200 := min_le_right _ _
    have h0 : 0 < min (1/10) (ε / 200) := by positivity
    nlinarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = m^3/216 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hL1 : L ≤ 1 := by rw [hL]; nlinarith [pow_le_one₀ (n := 3) hm.le (by linarith : m ≤ 1)]
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 13 * (2 * (|KK L| * d ^ (1/16 : ℝ) * (R0 * (2 * G0)))) ≤ ε / 2 := by
    set C := 13 * 2 * (|KK L| * |R0 * (2 * G0)|) with hC
    have hC0 : 0 ≤ C := by positivity
    set δ := ε / (2 * (C + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    refine ⟨min (1/4) (δ^16), by positivity, min_le_left _ _, ?_⟩
    have h1 : (min (1/4) (δ^16)) ^ (1/16 : ℝ) ≤ δ := by
      calc _ ≤ (δ^16) ^ (1/16 : ℝ) := Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by norm_num)
        _ = δ := by rw [← Real.rpow_natCast δ 16, ← Real.rpow_mul hδ0.le]; norm_num
    set e := (min (1/4) (δ^16)) ^ (1/16 : ℝ)
    have he : 0 ≤ e := by positivity
    have h2 : |KK L| * e * (R0 * (2 * G0)) ≤ |KK L| * e * |R0 * (2 * G0)| := by gcongr; exact le_abs_self _
    have h3 : C * e ≤ ε / 2 := by
      calc C * e ≤ (C + 1) * δ := by gcongr; linarith
        _ = ε / 2 := by rw [hδ]; field_simp
    calc _ ≤ 13 * (2 * (|KK L| * e * |R0 * (2 * G0)|)) := by gcongr
      _ = C * e := by rw [hC]; ring
      _ ≤ _ := h3
  exact ⟨m, d, L, hm, hm1, hL, hd, hd1, hL0, hL1, hm2, hd2⟩

theorem alg_energy {p q a b w t s g : ℝ} (h1 : s^2 ≤ g^2) (h2 : t * w ≤ g^2) :
    (p - a)^2 + (q - b)^2 + s^2 ≤ 4 * p^2 + 4 * q^2 + 5 * g^2 - 4 * ((p - a) * a + (q - b) * b + t * w) := by
  nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg a, sq_nonneg b, sq_nonneg (p - a), sq_nonneg (q - b)]

theorem energy_abs {μ : Measure X} {p q a b w t s g : X → ℝ} {B : ℝ} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) (hw : MemLp w 2 μ) (ht : MemLp t 2 μ) (hs : MemLp s 2 μ) (hg : MemLp g 2 μ)
    (h1 : ∀ᵐ x ∂μ, s x ^ 2 ≤ g x ^ 2) (h2 : ∀ᵐ x ∂μ, t x * w x ≤ g x ^ 2)
    (h0 : ∫ x, ((p x - a x) * a x + (q x - b x) * b x + t x * w x) ∂μ = 0)
    (Bp : ∫ x, p x ^ 2 ∂μ ≤ B) (Bq : ∫ x, q x ^ 2 ∂μ ≤ B) (Bg : ∫ x, g x ^ 2 ∂μ ≤ B) :
    ∫ x, ((p x - a x)^2 + (q x - b x)^2 + s x ^ 2) ∂μ ≤ 13 * B := by
  have i0 : Integrable (fun x => (p x - a x) * a x + (q x - b x) * b x + t x * w x) μ :=
    (((hp.sub ha).integrable_mul ha).add ((hq.sub hb).integrable_mul hb)).add (ht.integrable_mul hw)
  have jL : Integrable (fun x => (p x - a x)^2 + (q x - b x)^2 + s x ^ 2) μ :=
    ((hp.sub ha).integrable_sq.add (hq.sub hb).integrable_sq).add hs.integrable_sq
  have q1 : Integrable (fun x => 4 * p x ^ 2 + 4 * q x ^ 2) μ := (hp.integrable_sq.const_mul 4).add (hq.integrable_sq.const_mul 4)
  have q2 : Integrable (fun x => 4 * p x ^ 2 + 4 * q x ^ 2 + 5 * g x ^ 2) μ := q1.add (hg.integrable_sq.const_mul 5)
  have mono := integral_mono_ae jL (g := fun x => (4 * p x ^ 2 + 4 * q x ^ 2 + 5 * g x ^ 2)
      - 4 * ((p x - a x) * a x + (q x - b x) * b x + t x * w x)) (q2.sub (i0.const_mul 4)) (by
    filter_upwards [h1, h2] with x h1 h2
    exact alg_energy h1 h2)
  refine mono.trans ?_
  rw [integral_sub q2 (i0.const_mul 4), integral_add q1 (hg.integrable_sq.const_mul 5),
    integral_add (hp.integrable_sq.const_mul 4) (hq.integrable_sq.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h0]
  linarith

theorem aem {k : X → ℝ} (hk : ContinuousOn k PP) : AEStronglyMeasurable k mm :=
  (hk.aestronglyMeasurable PP_open.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

theorem sinb (s : ℝ) : |Real.sin (2 * s) / 2| ≤ |Real.sin s| := by
  rw [Real.sin_two_mul, show 2 * Real.sin s * Real.cos s / 2 = Real.sin s * Real.cos s by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one s)

theorem sinL2 {F g : X → ℝ} (hF : AEStronglyMeasurable F mm) (gL : MemLp g 2 mm)
    (key : ∀ᵐ x ∂mm, |Real.sin (F x)| / x.1 ≤ g x) :
    MemLp (fun x => Real.sin (F x) / x.1) 2 mm ∧ MemLp (fun x => Real.sin (2 * F x) / 2 / x.1) 2 mm := by
  constructor
  · refine gL.of_le ((Real.continuous_sin.comp_aestronglyMeasurable hF).div₀ measurable_fst.aestronglyMeasurable) ?_
    filter_upwards [key, mm_ae] with x h1 hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (PP_pos x hx)]; exact h1.trans (le_abs_self _)
  · refine gL.of_le ?_ ?_
    · have := (Real.continuous_sin.comp_aestronglyMeasurable (hF.const_mul 2)).mul_const (2⁻¹)
      exact (this.congr (Eventually.of_forall fun x => by simp [div_eq_mul_inv])).div₀ measurable_fst.aestronglyMeasurable
    · filter_upwards [key, mm_ae] with x h1 hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (PP_pos x hx)]
      exact ((div_le_div_of_nonneg_right (sinb _) (PP_pos x hx).le).trans h1).trans (le_abs_self _)
end HM
end HMPsec

section HMP2sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem hSp {m d L : ℝ} (hm : 0 < m) (hL0 : 0 < L) (hL1 : L ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/2) :
    MemLp (Sp (Fp m d)) 2 mm := by
  have h := dFp_L2 (L := L) hm hL0 hd hd1
  refine memLp_vec h.1.1 h.2.1 (sinL2 (aem (Fp_cd m d (n := 1)).continuousOn) (g0_L2 (L := L) hm hL0 hd hd1).1 ?_).2
  filter_upwards [mm_ae] with x hx
  exact (g0_props hm hL0.le hL1 hd hd1 hx).2.2 _ (Fm_le_Fp hm hL0.le hL1 hd hd1 hx) le_rfl
theorem hSm {m d L : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hL : L = m^3/216) (hL0 : 0 < L) (hL1 : L ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/2) :
    MemLp (Sp (Fm m L d)) 2 mm := by
  have h := dFm_L2 hm hm1 hL hd hd1
  refine memLp_vec h.1 h.2 (sinL2 (aem (Fm_cd m L d).continuousOn) (g0_L2 (L := L) hm hL0 hd hd1).1 ?_).2
  filter_upwards [mm_ae] with x hx
  exact (g0_props hm hL0.le hL1 hd hd1 hx).2.2 _ le_rfl (Fm_le_Fp hm hL0.le hL1 hd hd1 hx)
theorem hWL {m d L : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hL : L = m^3/216) (hL0 : 0 < L) (hL1 : L ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/2) :
    MemLp (J (Fp m d - Fm m L d)) 2 mm := by
  have h := dFm_L2 hm hm1 hL hd hd1
  have h' := dFp_L2 (L := L) hm hL0 hd hd1
  have cP : ContDiffOn ℝ 1 (Fp m d) PP := Fp_cd m d
  have cM := Fm_cd m L d
  have hr : ∀ x ∈ PP, (x.1:ℝ) ≠ 0 := fun x hx => (PP_pos x hx).ne'
  have hW2 : MemLp (fun x => (Fp m d x - Fm m L d x) / x.1) 2 mm := by
    refine (g0_L2 (L := L) hm hL0 hd hd1).1.of_le (aem ((cP.continuousOn.sub cM.continuousOn).div (by fun_prop) hr)) ?_
    filter_upwards [mm_ae] with x hx
    have h1 := (g0_props (L := L) hm hL0.le hL1 hd hd1 hx).2.1
    rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 (Fm_le_Fp hm hL0.le hL1 hd hd1 hx)) (PP_pos x hx).le)]
    exact h1.trans (le_abs_self _)
  refine (memLp_vec (h'.1.1.sub h.1) (h'.2.1.sub h.2) hW2).ae_eq ?_
  filter_upwards [mm_ae] with x hx
  have := J_sub_on PP_open cP cM hx
  unfold J; rw [this]; rfl
theorem Hsup {m d : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hd : 0 < d) (hd1 : d ≤ 1) (φ : X → ℝ) (hφ : Tst PP φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, inner ℝ (Sp (Fp m d) x) (J φ x) ∂mm := by
  rw [weak_form (ap_cd m d) (bp_cd d) (fun x hx => ?_) (fun x hx => ?_) (Fp_cd m d (n := 1)).continuousOn hφ]
  · refine setIntegral_nonneg PP_open.measurableSet fun x hx => mul_nonneg (hφ0 x) ?_
    exact sub_nonneg.2 (Fp_super hm hm1 hd hd1 hx)
  · rw [Fp_d1 m d hx]; unfold ap; ring
  · rw [Fp_d2 m d hx]; unfold bp; ring
theorem Hsub {m d L : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/10) (hL : L = m^3/216) (hd : 0 < d) (hd1 : d ≤ 1) (φ : X → ℝ) (hφ : Tst PP φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, inner ℝ (Sp (Fm m L d) x) (J φ x) ∂mm ≤ 0 := by
  rw [weak_form (am_cd m L d) (bm_cd m L d) (fun x hx => Fm_d1 m L d hx) (fun x hx => Fm_d2 m L d hx) (Fm_cd m L d).continuousOn hφ]
  refine setIntegral_nonpos PP_open.measurableSet fun x hx => mul_nonpos_of_nonneg_of_nonpos (hφ0 x) ?_
  exact sub_nonpos.2 (Fm_sub hm hm1 hL hd hd1 hx)
end HM
end HMP2sec

section HMP3sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

/-- abstract final step, for general barriers -/
theorem planar_abs {P0 M0 g : X → ℝ} {B : ℝ} (cP : ContDiffOn ℝ 1 P0 PP) (cM : ContDiffOn ℝ 1 M0 PP)
    (hSp : MemLp (Sp P0) 2 mm) (hSm : MemLp (Sp M0) 2 mm) (hWL : MemLp (J (P0 - M0)) 2 mm) (hle : ∀ x ∈ PP, M0 x ≤ P0 x)
    (hsup : ∀ φ, Tst PP φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, inner ℝ (Sp P0 x) (J φ x) ∂mm)
    (hsub : ∀ φ, Tst PP φ → (∀ x, 0 ≤ φ x) → ∫ x, inner ℝ (Sp M0 x) (J φ x) ∂mm ≤ 0)
    (gL : MemLp g 2 mm) (gW : ∀ x ∈ PP, (P0 x - M0 x) / x.1 ≤ g x)
    (gs : ∀ x ∈ PP, ∀ s, M0 x ≤ s → s ≤ P0 x → |Real.sin s| / x.1 ≤ g x)
    (Bg : ∫ x, g x ^ 2 ∂mm ≤ B) (B1 : ∫ x, fderiv ℝ P0 x (1,0) ^ 2 ∂mm ≤ B) (B2 : ∫ x, fderiv ℝ P0 x (0,1) ^ 2 ∂mm ≤ B) :
    ∃ h ∈ H PP mm, (∀ᵐ x ∂mm, M0 x ≤ P0 x - x.1 * h x 2 ∧ P0 x - x.1 * h x 2 ≤ P0 x) ∧
      MemLp (fun x => (!₂[fderiv ℝ P0 x (1,0) - h x 0, fderiv ℝ P0 x (0,1) - h x 1, Real.sin (2 * (P0 x - x.1 * h x 2)) / 2 / x.1] : E)) 2 mm ∧
      MemLp (fun x => Real.sin (P0 x - x.1 * h x 2) / x.1) 2 mm ∧
      (∀ k ∈ H PP mm, ∫ x, inner ℝ (!₂[fderiv ℝ P0 x (1,0) - h x 0, fderiv ℝ P0 x (0,1) - h x 1, Real.sin (2 * (P0 x - x.1 * h x 2)) / 2 / x.1] : E) (k x) ∂mm = 0) ∧
      ∫ x, ((fderiv ℝ P0 x (1,0) - h x 0)^2 + (fderiv ℝ P0 x (0,1) - h x 1)^2 + (Real.sin (P0 x - x.1 * h x 2) / x.1)^2) ∂mm ≤ 13 * B := by
  obtain ⟨h, hh, hb, hA, hO⟩ := exist PP_open PP_pos mm_ae cP cM hSp hSm hWL (aem cP.continuousOn) hle hsup hsub
  have hb' : ∀ᵐ x ∂mm, M0 x ≤ P0 x - x.1 * h x 2 ∧ P0 x - x.1 * h x 2 ≤ P0 x := by
    filter_upwards [hb] with x hx
    constructor <;> linarith [hx.1, hx.2]
  have hfm : AEStronglyMeasurable (fun x => P0 x - x.1 * h x 2) mm := (aem cP.continuousOn).sub
    (measurable_fst.aestronglyMeasurable.mul (comp_meas (Lp.aestronglyMeasurable h) 2))
  have hsg : ∀ᵐ x ∂mm, |Real.sin (P0 x - x.1 * h x 2)| / x.1 ≤ g x := by
    filter_upwards [hb', mm_ae] with x h1 hx using gs x hx _ h1.1 h1.2
  obtain ⟨s1, s2⟩ := sinL2 hfm gL hsg
  have p1 := comp_L2 hSp 0
  have p2 := comp_L2 hSp 1
  have c0 := comp_L2 (Lp.memLp h) 0
  have c1 := comp_L2 (Lp.memLp h) 1
  have c2 := comp_L2 (Lp.memLp h) 2
  have hweak : ∀ k ∈ H PP mm, ∫ x, inner ℝ (!₂[fderiv ℝ P0 x (1,0) - h x 0, fderiv ℝ P0 x (0,1) - h x 1, Real.sin (2 * (P0 x - x.1 * h x 2)) / 2 / x.1] : E) (k x) ∂mm = 0 := by
    intro k hk
    have := hO k hk
    rw [L2.inner_def] at this
    refine Eq.trans ?_ this
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hA.toLp _) h, hA.coeFn_toLp] with x e1 e2
    rw [e1, Pi.sub_apply, e2]
    congr 1
    ext i; fin_cases i
    · rfl
    · rfl
    · change Real.sin (2 * (P0 x - x.1 * h x 2)) / 2 / x.1 = (h x 2 + Real.sin (2 * (P0 x - x.1 * h x 2)) / 2 / x.1) - h x 2
      ring
  refine ⟨h, hh, hb', memLp_vec (p1.sub c0) (p2.sub c1) s2, s1, hweak, ?_⟩
  refine energy_abs (g := g) p1 p2 c0 c1 c2 s2 s1 gL ?_ ?_ ?_ B1 B2 Bg
  · filter_upwards [hsg, mm_ae] with x h1 hx
    rw [← sq_abs, abs_div, abs_of_pos (PP_pos x hx)]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (PP_pos x hx).le) h1 2
  · filter_upwards [hsg, hb, mm_ae] with x h1 h2 hx
    have hx1 := PP_pos x hx
    have b2 : 0 ≤ h x 2 := nonneg_of_mul_nonneg_right h2.1 hx1
    have b3 : h x 2 ≤ g x := by
      refine le_trans ?_ (gW x hx)
      rw [le_div_iff₀ hx1]; linarith [h2.2]
    have b5 : Real.sin (2 * (P0 x - x.1 * h x 2)) / 2 / x.1 ≤ g x :=
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (sinb _)) hx1.le).trans h1
    calc _ ≤ g x * h x 2 := mul_le_mul_of_nonneg_right b5 b2
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left b3 (b2.trans b3)
  · refine Eq.trans ?_ (hweak h hh)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [E_inner]; rfl

theorem planar {ε : ℝ} (hε : 0 < ε) : ∃ m d L : ℝ, 0 < m ∧ m ≤ 1/10 ∧ L = m^3/216 ∧ 0 < d ∧ d ≤ 1/4 ∧
    ∃ h ∈ H PP mm, (∀ᵐ x ∂mm, Fm m L d x ≤ ff m d h x ∧ ff m d h x ≤ Fp m d x) ∧
      MemLp (Sp (Fp m d)) 2 mm ∧
      MemLp (DD m d h) 2 mm ∧ MemLp (fun x => Real.sin (ff m d h x) / x.1) 2 mm ∧
      (∀ k ∈ H PP mm, ∫ x, inner ℝ (DD m d h x) (k x) ∂mm = 0) ∧
      ∫ x, (DD m d h x 0 ^ 2 + DD m d h x 1 ^ 2 + (Real.sin (ff m d h x) / x.1)^2) ∂mm ≤ ε := by
  obtain ⟨m, d, L, hm, hm1, hL, hd, hd4, hL0, hL1, hm2, hd2⟩ := params hε
  have hd1 : d ≤ 1/2 := by linarith
  have hd1' : d ≤ 1 := by linarith
  obtain ⟨gL, gI⟩ := g0_L2 (L := L) hm hL0 hd hd1
  have hp := dFp_L2 (L := L) hm hL0 hd hd1
  have BI := (BB_int (m := m) (L := L) hd hd1).2
  obtain ⟨h, hh, a1, a2, a3, a4, a5⟩ := planar_abs (Fp_cd m d) (Fm_cd m L d) (hSp hm hL0 hL1 hd hd1)
    (hSm hm hm1 hL hL0 hL1 hd hd1) (hWL hm hm1 hL hL0 hL1 hd hd1) (fun x hx => Fm_le_Fp hm hL0.le hL1 hd hd1 hx)
    (Hsup hm hm1 hd hd1') (Hsub hm hm1 hL hd hd1') gL
    (fun x hx => (g0_props hm hL0.le hL1 hd hd1 hx).2.1) (fun x hx => (g0_props hm hL0.le hL1 hd hd1 hx).2.2) gI hp.1.2 hp.2.2
  exact ⟨m, d, L, hm, hm1, hL, hd, hd4, h, hh, a1, hSp hm hL0 hL1 hd hd1, a2, a3, a4, a5.trans (by linarith)⟩
end HM
end HMP3sec

section HMMsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

abbrev Sp3 := EuclideanSpace ℝ (Fin 3)
noncomputable def Pol (p : X × ℝ) : Sp3 := !₂[p.1.1 * Real.cos p.2, p.1.1 * Real.sin p.2, p.1.2]
noncomputable def RR (y : Sp3) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
noncomputable def pr (y : Sp3) : X := (RR y, y 2)
def Cyl : Set Sp3 := pr ⁻¹' PP
noncomputable def th : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
noncomputable def nn : Measure (X × ℝ) := mm.prod th

theorem RR_cont : Continuous RR := by unfold RR; fun_prop
theorem pr_cont : Continuous pr := RR_cont.prodMk (by fun_prop)
theorem Cyl_open : IsOpen Cyl := PP_open.preimage pr_cont
theorem Pol_cont : Continuous Pol := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun p : X × ℝ => p.1.1 * Real.cos p.2; fun_prop
  · change Continuous fun p : X × ℝ => p.1.1 * Real.sin p.2; fun_prop
  · change Continuous fun p : X × ℝ => p.1.2; fun_prop
theorem pr_Pol {p : X × ℝ} (h : 0 ≤ p.1.1) : pr (Pol p) = p.1 := by
  have : RR (Pol p) = p.1.1 := by
    unfold RR
    change Real.sqrt ((p.1.1 * Real.cos p.2)^2 + (p.1.1 * Real.sin p.2)^2) = _
    rw [show (p.1.1 * Real.cos p.2)^2 + (p.1.1 * Real.sin p.2)^2 = p.1.1^2 * (Real.sin p.2^2 + Real.cos p.2^2) by ring,
      Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq h]
  exact Prod.ext this rfl

instance : IsFiniteMeasure th := by unfold th; infer_instance

theorem lint_sp3 (g : Sp3 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y = ∫⁻ z : ℝ, ∫⁻ q : ℝ × ℝ, g !₂[q.1, q.2, z] := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [← h1.lintegral_comp hg]
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have hg1 : Measurable fun a => g ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm a) := hg.comp (MeasurableEquiv.measurable _)
  rw [← h2.lintegral_comp hg1]
  have hg2 : Measurable fun a : ℝ × (Fin 2 → ℝ) => g ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm a)) := hg1.comp (MeasurableEquiv.measurable _)
  rw [Measure.volume_eq_prod, lintegral_prod _ hg2.aemeasurable]
  refine lintegral_congr fun z => ?_
  have h3 := (volume_preserving_finTwoArrow ℝ).symm
  have hg3 : Measurable fun a : Fin 2 → ℝ => g ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm (z, a))) := hg2.comp measurable_prodMk_left
  rw [← h3.lintegral_comp hg3]
  refine lintegral_congr fun q => ?_
  congr 1
  ext i
  fin_cases i <;> rfl

theorem Pol_mp : MeasurePreserving Pol nn (volume.restrict Cyl) := by
  refine ⟨Pol_cont.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply Pol_cont.measurable hA, Measure.restrict_apply hA,
    ← lintegral_indicator_one (hA.inter Cyl_open.measurableSet),
    lint_sp3 _ (measurable_one.indicator (hA.inter Cyl_open.measurableSet))]
  set I : Sp3 → ℝ≥0∞ := (A ∩ Cyl).indicator 1 with hI
  have hIm : Measurable I := measurable_one.indicator (hA.inter Cyl_open.measurableSet)
  have hIP : Measurable fun p : X × ℝ => I (Pol p) := hIm.comp Pol_cont.measurable
  have e1 : ∀ z : ℝ, ∫⁻ q : ℝ × ℝ, I !₂[q.1, q.2, z] =
      ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * I (Pol ((p.1, z), p.2)) := by
    intro z
    rw [← lintegral_comp_polarCoord_symm]
    rfl
  simp_rw [e1]
  have e2 : ∀ z : ℝ, ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * I (Pol ((p.1, z), p.2)) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ t, ENNReal.ofReal r * I (Pol ((r, z), t)) ∂th := by
    intro z
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · rfl
    · have : Measurable fun p : ℝ × ℝ => ((p.1, z), p.2) := by fun_prop
      exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hIP.comp this)).aemeasurable
  simp_rw [e2]
  have hk : Measurable fun x : X => ∫⁻ t, I (Pol (x, t)) ∂th := hIP.lintegral_prod_right'
  have e3 : ∀ z r : ℝ, ∫⁻ t, ENNReal.ofReal r * I (Pol ((r, z), t)) ∂th = ENNReal.ofReal r * ∫⁻ t, I (Pol ((r, z), t)) ∂th := by
    intro z r
    exact lintegral_const_mul _ (hIP.comp measurable_prodMk_left)
  simp_rw [e3]
  -- left side
  rw [nn, ← lintegral_indicator_one (Pol_cont.measurable hA), lintegral_prod _ (measurable_one.indicator (Pol_cont.measurable hA)).aemeasurable]
  have hk2 : Measurable fun x : X => ∫⁻ t, (Pol ⁻¹' A).indicator (1 : X × ℝ → ℝ≥0∞) (x, t) ∂th :=
    (measurable_one.indicator (Pol_cont.measurable hA)).lintegral_prod_right'
  rw [mm, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hk2]
  have e4 : ∫⁻ z : ℝ, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * ∫⁻ t, I (Pol ((r, z), t)) ∂th =
      ∫⁻ x in Ioi (0:ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal x.1 * ∫⁻ t, I (Pol (x, t)) ∂th := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm]
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul hk).aemeasurable
  rw [e4, ← lintegral_indicator PP_open.measurableSet, ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ PP
  · have hx1 := PP_pos x hx
    rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Ioi (0:ℝ) ×ˢ univ from ⟨hx1, trivial⟩)]
    simp only [Pi.mul_apply]
    congr 1
    refine lintegral_congr fun t => ?_
    have : Pol (x, t) ∈ Cyl := by change pr (Pol (x, t)) ∈ PP; rw [pr_Pol hx1.le]; exact hx
    by_cases hA' : Pol (x, t) ∈ A
    · rw [indicator_of_mem (show (x, t) ∈ Pol ⁻¹' A from hA'), hI, indicator_of_mem (show Pol (x, t) ∈ A ∩ Cyl from ⟨hA', this⟩)]; rfl
    · rw [indicator_of_notMem (show (x, t) ∉ Pol ⁻¹' A from hA'), hI, indicator_of_notMem fun h => hA' h.1]
  · rw [indicator_of_notMem hx]
    by_cases hx1 : 0 < x.1
    · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) ×ˢ univ from ⟨hx1, trivial⟩)]
      have : ∀ t, I (Pol (x, t)) = 0 := fun t => by
        rw [hI]; refine indicator_of_notMem (fun h => hx ?_) _
        have h2 : pr (Pol (x, t)) ∈ PP := h.2
        rwa [pr_Pol hx1.le] at h2
      simp [this]
    · rw [indicator_of_notMem fun h => hx1 h.1]
end HM
end HMMsec

section HMQsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

/-! radial integrals -/
theorem pr_map : Measure.map pr (volume.restrict Cyl) = th univ • mm := by
  rw [← Pol_mp.map_eq, Measure.map_map pr_cont.measurable Pol_cont.measurable]
  have : (pr ∘ Pol) =ᵐ[nn] Prod.fst := by
    have h1 : ∀ᵐ p ∂nn, p.1 ∈ PP := Measure.quasiMeasurePreserving_fst.ae mm_ae
    filter_upwards [h1] with p hp using pr_Pol (PP_pos _ hp).le
  rw [Measure.map_congr this, nn, Measure.map_fst_prod]

theorem th_ne : th univ ≠ ⊤ := measure_ne_top _ _
theorem pr_qmp : Measure.QuasiMeasurePreserving pr (volume.restrict Cyl) mm := by
  refine ⟨pr_cont.measurable, ?_⟩
  rw [pr_map]; exact Measure.smul_absolutelyContinuous
theorem pr_memLp {F : Type*} [NormedAddCommGroup F] {g : X → F} {p : ℝ≥0∞} (hg : MemLp g p mm) :
    MemLp (fun y => g (pr y)) p (volume.restrict Cyl) := by
  have h1 : MemLp g p (Measure.map pr (volume.restrict Cyl)) := by rw [pr_map]; exact hg.smul_measure th_ne
  exact h1.comp_of_map pr_cont.measurable.aemeasurable
theorem pr_int {F : Type*} [NormedAddCommGroup F] {g : X → F} (hg : Integrable g mm) :
    IntegrableOn (fun y => g (pr y)) Cyl := by
  rw [← memLp_one_iff_integrable] at hg
  exact memLp_one_iff_integrable.1 (pr_memLp hg)
theorem pr_integral {g : X → ℝ} (hg : AEStronglyMeasurable g mm) :
    ∫ y in Cyl, g (pr y) = (th univ).toReal * ∫ x, g x ∂mm := by
  have h1 : AEStronglyMeasurable g (Measure.map pr (volume.restrict Cyl)) := by rw [pr_map]; exact hg.smul_measure _
  rw [← integral_map pr_cont.measurable.aemeasurable h1, pr_map, integral_smul_measure]; rfl

/-! integration by parts on `Cyl` -/
theorem cyl_ibp {ζ g : Sp3 → ℝ} (hζ : ContDiff ℝ 1 ζ) (hs : HasCompactSupport ζ) (hsub : tsupport ζ ⊆ Cyl)
    (hg : ContDiffOn ℝ 1 g Cyl) (v : Sp3) :
    ∫ y in Cyl, ζ y * fderiv ℝ g y v = - ∫ y in Cyl, fderiv ℝ ζ y v * g y := by
  set G : Sp3 → ℝ := Cyl.indicator fun y => ζ y * g y
  have hev : ∀ y ∈ Cyl, G =ᶠ[𝓝 y] fun y => ζ y * g y := fun y hy => by
    filter_upwards [Cyl_open.mem_nhds hy] with w hw using indicator_of_mem hw _
  have hsG : Function.support G ⊆ Function.support ζ := by
    intro y hy h0
    have hyC : y ∈ Cyl := by by_contra hn; exact hy (indicator_of_notMem hn _)
    exact hy (by change Cyl.indicator _ y = 0; rw [indicator_of_mem hyC, h0, zero_mul])
  have hGc : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport ζ
    · exact (hζ.contDiffAt.mul (hg.contDiffAt (Cyl_open.mem_nhds (hsub hy)))).congr_of_eventuallyEq (hev y (hsub hy))
    · have : G =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hy] with w hw
        by_contra hne; exact hw (subset_tsupport ζ (hsG hne))
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hGs : HasCompactSupport G := hs.mono hsG
  have hi := ((hGc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
    (hGs.fderiv_apply ℝ v) (μ := volume)
  have h0 : ∫ y, fderiv ℝ G y v = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Sp3)) (f := G) (g := fun _ => (1:ℝ)) (v := v)
      (by simpa using hi) (by simp) (by simpa using hGc.continuous.integrable_of_hasCompactSupport hGs)
      (fun x _ => hGc.differentiable one_ne_zero x) (fun x _ => differentiableAt_const _)
    simpa using this
  have hloc : ∀ {k : Sp3 → ℝ}, ContinuousOn k Cyl → (∀ x, x ∉ tsupport ζ → k x = 0) → IntegrableOn k Cyl := by
    intro k hk hk0
    have h1 : IntegrableOn k (tsupport ζ) := (hk.mono hsub).integrableOn_compact hs
    refine (h1.integrable_indicator (isClosed_tsupport ζ).measurableSet).integrableOn.congr_fun (fun x _ => ?_) Cyl_open.measurableSet
    by_cases hx : x ∈ tsupport ζ
    · exact indicator_of_mem hx k
    · rw [indicator_of_notMem hx, hk0 x hx]
  have i1 : IntegrableOn (fun y => ζ y * fderiv ℝ g y v) Cyl := by
    refine hloc (hζ.continuous.continuousOn.mul ((hg.continuousOn_fderiv_of_isOpen Cyl_open le_rfl).clm_apply continuousOn_const)) ?_
    intro x hx; simp [image_eq_zero_of_notMem_tsupport hx]
  have i2 : IntegrableOn (fun y => fderiv ℝ ζ y v * g y) Cyl := by
    refine hloc (((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.mul hg.continuousOn) ?_
    intro x hx
    have h2 : fderiv ℝ ζ x = 0 := by by_contra hne; exact hx (support_fderiv_subset ℝ (f := ζ) hne)
    simp [h2]
  have hsupp : ∀ x ∉ Cyl, fderiv ℝ G x v = 0 := fun x hx => by
    have : x ∉ tsupport G := fun h' => hx (hsub (closure_mono hsG h'))
    have h2 : fderiv ℝ G x = 0 := by by_contra hne; exact this (support_fderiv_subset ℝ (f := G) hne)
    rw [h2]; rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp] at h0
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h0]
  refine setIntegral_congr_fun Cyl_open.measurableSet fun y hy => ?_
  rw [(hev y hy).fderiv_eq, fderiv_fun_mul (hζ.differentiable one_ne_zero y)
    ((hg.contDiffAt (Cyl_open.mem_nhds hy)).differentiableAt one_ne_zero)]
  simp; ring

/-! the map -/
noncomputable def cc (y : Sp3) : ℝ := y 0 / RR y
noncomputable def ss (y : Sp3) : ℝ := y 1 / RR y
theorem RR_pos {y : Sp3} (hy : y ∈ Cyl) : 0 < RR y := (PP_pos _ hy : 0 < (pr y).1)
theorem RR_sq (y : Sp3) : RR y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
theorem cs_one {y : Sp3} (hy : 0 < RR y) : cc y ^ 2 + ss y ^ 2 = 1 := by
  unfold cc ss; have := RR_sq y; field_simp; linarith

noncomputable def UU (f : ℝ) (y : Sp3) : Sp3 := !₂[Real.sin f * cc y, Real.sin f * ss y, Real.cos f]
noncomputable def nu (f : ℝ) (y : Sp3) : Sp3 := !₂[Real.cos f * cc y, Real.cos f * ss y, -Real.sin f]
noncomputable def tau (y : Sp3) : Sp3 := !₂[-ss y, cc y, 0]
/-- derivative of `U` with `p0 = f_r`, `p1 = f_z` -/
noncomputable def dU (f p0 p1 : ℝ) (y : Sp3) : Fin 3 → Sp3 :=
  ![(cc y * p0) • nu f y - (ss y * (Real.sin f / RR y)) • tau y,
    (ss y * p0) • nu f y + (cc y * (Real.sin f / RR y)) • tau y,
    p1 • nu f y]

theorem coord_cd {n : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ n (fun y : Sp3 => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Sp3 →L[ℝ] ℝ).contDiff
theorem RR_cd : ContDiffOn ℝ 1 RR Cyl := by
  have : ContDiffOn ℝ 1 (fun y : Sp3 => y 0 ^ 2 + y 1 ^ 2) Cyl := (((coord_cd 0).pow 2).add ((coord_cd 1).pow 2)).contDiffOn
  refine this.sqrt fun y hy => ?_
  have := RR_pos hy; have h2 := RR_sq y; nlinarith
theorem pr_cd : ContDiffOn ℝ 1 pr Cyl := RR_cd.prodMk (coord_cd 2).contDiffOn
theorem UU_cd {F : X → ℝ} (hF : ContDiffOn ℝ 1 F PP) (j : Fin 3) : ContDiffOn ℝ 1 (fun y => UU (F (pr y)) y j) Cyl := by
  have hG : ContDiffOn ℝ 1 (fun y => F (pr y)) Cyl := hF.comp pr_cd fun y hy => hy
  have h0 : ∀ y ∈ Cyl, RR y ≠ 0 := fun y hy => (RR_pos hy).ne'
  fin_cases j
  · exact (Real.contDiff_sin.comp_contDiffOn hG).mul ((coord_cd 0).contDiffOn.div RR_cd h0)
  · exact (Real.contDiff_sin.comp_contDiffOn hG).mul ((coord_cd 1).contDiffOn.div RR_cd h0)
  · exact Real.contDiff_cos.comp_contDiffOn hG

theorem RR_fd {y : Sp3} (hy : y ∈ Cyl) : ∃ L : Sp3 →L[ℝ] ℝ, HasFDerivAt RR L y ∧ ∀ v, L v = cc y * v 0 + ss y * v 1 := by
  have hR := RR_pos hy
  have hRs := RR_sq y
  have p : ∀ k : Fin 3, HasFDerivAt (fun y : Sp3 => y k) (EuclideanSpace.proj (𝕜 := ℝ) k : Sp3 →L[ℝ] ℝ) y :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k : Sp3 →L[ℝ] ℝ).hasFDerivAt
  have dR := ((((p 0).pow 2).add ((p 1).pow 2))).sqrt (by change y 0 ^ 2 + y 1 ^ 2 ≠ 0; nlinarith)
  refine ⟨_, dR, fun v => ?_⟩
  change (1 / (2 * RR y)) * ((2 • y 0 ^ (2 - 1)) * v 0 + (2 • y 1 ^ (2 - 1)) * v 1) = _
  unfold cc ss
  simp only [nsmul_eq_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp
theorem quot_fd {y : Sp3} (hy : y ∈ Cyl) (k : Fin 3) : ∃ L : Sp3 →L[ℝ] ℝ, HasFDerivAt (fun y : Sp3 => y k / RR y) L y ∧
    ∀ v, L v = (v k - y k / RR y * (cc y * v 0 + ss y * v 1)) / RR y := by
  have hR := (RR_pos hy).ne'
  obtain ⟨L, h1, h2⟩ := RR_fd hy
  have p : HasFDerivAt (fun y : Sp3 => y k) (EuclideanSpace.proj (𝕜 := ℝ) k : Sp3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) k : Sp3 →L[ℝ] ℝ).hasFDerivAt
  have d := p.fun_mul ((hasDerivAt_inv hR).comp_hasFDerivAt y h1)
  refine ⟨_, d, fun v => ?_⟩
  change y k * (-(RR y ^ 2)⁻¹ * L v) + (RR y)⁻¹ * v k = _
  rw [h2]; field_simp; ring

theorem comp_fd {F : X → ℝ} (hF : ContDiffOn ℝ 1 F PP) {y : Sp3} (hy : y ∈ Cyl) :
    ∃ L : Sp3 →L[ℝ] ℝ, HasFDerivAt (fun y => F (pr y)) L y ∧
      ∀ v, L v = (cc y * v 0 + ss y * v 1) * fderiv ℝ F (pr y) (1,0) + v 2 * fderiv ℝ F (pr y) (0,1) := by
  obtain ⟨L, h1, h2⟩ := RR_fd hy
  have p : HasFDerivAt (fun y : Sp3 => y 2) (EuclideanSpace.proj (𝕜 := ℝ) 2 : Sp3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2 : Sp3 →L[ℝ] ℝ).hasFDerivAt
  have dpr : HasFDerivAt pr _ y := h1.prodMk p
  have dG := ((hF.contDiffAt (PP_open.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt.comp y dpr
  refine ⟨_, dG, fun v => ?_⟩
  change fderiv ℝ F (pr y) (L v, v 2) = _
  have : ((L v, v 2) : X) = (L v) • ((1,0) : X) + (v 2) • ((0,1) : X) := by simp
  rw [this, map_add, map_smul, map_smul, h2]; rfl

theorem UU_fderiv {F : X → ℝ} (hF : ContDiffOn ℝ 1 F PP) {y : Sp3} (hy : y ∈ Cyl) (i j : Fin 3) :
    fderiv ℝ (fun y => UU (F (pr y)) y j) y (EuclideanSpace.single i 1) =
      dU (F (pr y)) (fderiv ℝ F (pr y) (1,0)) (fderiv ℝ F (pr y) (0,1)) y i j := by
  have hR := (RR_pos hy).ne'
  have h1 := cs_one (RR_pos hy)
  obtain ⟨G, g1, g2⟩ := comp_fd hF hy
  obtain ⟨C, c1, c2⟩ := quot_fd hy 0
  obtain ⟨S', s1, s2⟩ := quot_fd hy 1
  have e0 : HasFDerivAt (fun y => UU (F (pr y)) y 0) _ y := g1.sin.fun_mul c1
  have e1 : HasFDerivAt (fun y => UU (F (pr y)) y 1) _ y := g1.sin.fun_mul s1
  have e2 : HasFDerivAt (fun y => UU (F (pr y)) y 2) _ y := g1.cos
  set A := fderiv ℝ F (pr y) (1,0)
  set B := fderiv ℝ F (pr y) (0,1)
  set f := F (pr y)
  have f0 : ∀ v, fderiv ℝ (fun y => UU (F (pr y)) y 0) y v = Real.sin f * C v + cc y * (Real.cos f * G v) := fun v => by
    rw [e0.fderiv]; rfl
  have f1 : ∀ v, fderiv ℝ (fun y => UU (F (pr y)) y 1) y v = Real.sin f * S' v + ss y * (Real.cos f * G v) := fun v => by
    rw [e1.fderiv]; rfl
  have f2 : ∀ v, fderiv ℝ (fun y => UU (F (pr y)) y 2) y v = -Real.sin f * G v := fun v => by
    rw [e2.fderiv]; rfl
  have hc : y 0 / RR y = cc y := rfl
  have hs : y 1 / RR y = ss y := rfl
  have h2 : ss y ^ 2 = 1 - cc y ^ 2 := by linarith
  have v0 : ∀ i k : Fin 3, (EuclideanSpace.single i (1:ℝ) : Sp3) k = if k = i then 1 else 0 := fun i k => by
    simp
  have key : fderiv ℝ (fun y => UU (F (pr y)) y j) y (EuclideanSpace.single i 1) =
    ![Real.sin f * C (EuclideanSpace.single i 1) + cc y * (Real.cos f * G (EuclideanSpace.single i 1)),
      Real.sin f * S' (EuclideanSpace.single i 1) + ss y * (Real.cos f * G (EuclideanSpace.single i 1)),
      -Real.sin f * G (EuclideanSpace.single i 1)] j := by
    fin_cases j
    · exact f0 _
    · exact f1 _
    · exact f2 _
  rw [key, c2, s2, g2, hc, hs]
  simp only [v0]
  fin_cases i <;> fin_cases j <;> simp [dU, nu, tau] <;> field_simp <;> (try rw [h2]) <;> ring
end HM
end HMQsec

section HMRsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

/-! pointwise bounds for the 3D field -/
theorem sp_norm_le (v : Sp3) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := E_norm_le v

theorem cc_le (y : Sp3) : |cc y| ≤ 1 := by
  unfold cc
  rcases eq_or_ne (RR y) 0 with h | h
  · simp [h]
  · have h0 : 0 < RR y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [abs_div, abs_of_pos h0, div_le_one h0]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (y 1)])
theorem ss_le (y : Sp3) : |ss y| ≤ 1 := by
  unfold ss
  rcases eq_or_ne (RR y) 0 with h | h
  · simp [h]
  · have h0 : 0 < RR y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [abs_div, abs_of_pos h0, div_le_one h0]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (y 0)])

theorem mul4 {a b : ℝ} (ha : |a| ≤ 1) : |a * b| ≤ |b| := by
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha

/-- entries of the difference -/
theorem dU_diff (f f' p0 p1 q0 q1 : ℝ) {y : Sp3} (hy : 0 < RR y) (i j : Fin 3) :
    |dU f p0 p1 y i j - dU f' q0 q1 y i j| ≤ |p0 - q0| + |p1 - q1| +
      (|Real.cos f - Real.cos f'| + |Real.sin f - Real.sin f'|) * (|q0| + |q1|) + |f - f'| / RR y := by
  have c1 := cc_le y
  have s1 := ss_le y
  have cf := Real.abs_cos_le_one f
  have sf := Real.abs_sin_le_one f
  have hs : |Real.sin f / RR y - Real.sin f' / RR y| ≤ |f - f'| / RR y := by
    rw [← sub_div, abs_div, abs_of_pos hy]
    exact div_le_div_of_nonneg_right (Real.abs_sin_sub_sin_le f f') hy.le
  have hs0 : 0 ≤ |f - f'| / RR y := by positivity
  set δ := |Real.cos f - Real.cos f'| + |Real.sin f - Real.sin f'|
  have hδ : 0 ≤ δ := by positivity
  have d1 : |Real.cos f - Real.cos f'| ≤ δ := le_add_of_nonneg_right (abs_nonneg _)
  have d2 : |Real.sin f - Real.sin f'| ≤ δ := le_add_of_nonneg_left (abs_nonneg _)
  have one2 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun ha hb => (mul4 ha).trans hb
  -- w p a - w q a'
  have T : ∀ w p q a a' : ℝ, |w| ≤ 1 → |a| ≤ 1 → |a - a'| ≤ δ → |w * (p * a - q * a')| ≤ |p - q| + δ * |q| := by
    intro w p q a a' hw ha haa
    refine (mul4 hw).trans ?_
    rw [show p * a - q * a' = a * (p - q) + (a - a') * q by ring]
    refine (abs_add_le _ _).trans (add_le_add (mul4 ha) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right haa (abs_nonneg _)
  have W : ∀ w : ℝ, |w| ≤ 1 → |w * (Real.sin f / RR y - Real.sin f' / RR y)| ≤ |f - f'| / RR y := fun w hw => (mul4 hw).trans hs
  have fin : ∀ A B p q : ℝ, |A| ≤ |p - q| + δ * |q| → |B| ≤ |f - f'| / RR y → |A + B| ≤ |p - q| + δ * |q| + |f - f'| / RR y :=
    fun A B p q h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
  have r0 : |p0 - q0| + δ * |q0| ≤ |p0 - q0| + |p1 - q1| + δ * (|q0| + |q1|) := by
    rw [mul_add]; nlinarith [abs_nonneg (p1 - q1), mul_nonneg hδ (abs_nonneg q1)]
  have r1 : |p1 - q1| + δ * |q1| ≤ |p0 - q0| + |p1 - q1| + δ * (|q0| + |q1|) := by
    rw [mul_add]; nlinarith [abs_nonneg (p0 - q0), mul_nonneg hδ (abs_nonneg q0)]
  have d2' : |-Real.sin f - -Real.sin f'| ≤ δ := by rw [show -Real.sin f - -Real.sin f' = -(Real.sin f - Real.sin f') by ring, abs_neg]; exact d2
  have sf' : |-Real.sin f| ≤ 1 := by rwa [abs_neg]
  have ns : |-ss y| ≤ 1 := by rwa [abs_neg]
  have F0 : ∀ A B : ℝ, |A| ≤ |p0 - q0| + δ * |q0| → |B| ≤ |f - f'| / RR y → |A + B| ≤ |p0 - q0| + |p1 - q1| + δ * (|q0| + |q1|) + |f - f'| / RR y :=
    fun A B h1 h2 => (fin A B p0 q0 h1 h2).trans (by linarith)
  have F1 : ∀ A : ℝ, |A| ≤ |p1 - q1| + δ * |q1| → |A| ≤ |p0 - q0| + |p1 - q1| + δ * (|q0| + |q1|) + |f - f'| / RR y :=
    fun A h1 => h1.trans (by linarith)
  fin_cases i <;> fin_cases j
  · convert F0 _ _ (T (cc y * cc y) p0 q0 _ _ (one2 c1 c1) cf d1) (W (ss y * ss y) (one2 s1 s1)) using 2
    simp [dU, nu, tau]; ring
  · convert F0 _ _ (T (cc y * ss y) p0 q0 _ _ (one2 c1 s1) cf d1) (W (-ss y * cc y) (one2 ns c1)) using 2
    simp [dU, nu, tau]; ring
  · convert F0 _ _ (T (cc y) p0 q0 _ _ c1 sf' d2') (W 0 (by simp)) using 2
    simp [dU, nu, tau]; ring
  · convert F0 _ _ (T (ss y * cc y) p0 q0 _ _ (one2 s1 c1) cf d1) (W (-ss y * cc y) (one2 ns c1)) using 2
    simp [dU, nu, tau]; ring
  · convert F0 _ _ (T (ss y * ss y) p0 q0 _ _ (one2 s1 s1) cf d1) (W (cc y * cc y) (one2 c1 c1)) using 2
    simp [dU, nu, tau]; ring
  · convert F0 _ _ (T (ss y) p0 q0 _ _ s1 sf' d2') (W 0 (by simp)) using 2
    simp [dU, nu, tau]; ring
  · convert F1 _ (T (cc y) p1 q1 _ _ c1 cf d1) using 2
    simp [dU, nu, tau]; ring
  · convert F1 _ (T (ss y) p1 q1 _ _ s1 cf d1) using 2
    simp [dU, nu, tau]; ring
  · convert F1 _ (T 1 p1 q1 _ _ (by simp) sf' d2') using 2
    simp [dU, nu, tau]

theorem UU_diff (f f' : ℝ) (y : Sp3) (j : Fin 3) : |UU f y j - UU f' y j| ≤ |f - f'| := by
  have h1 := Real.abs_sin_sub_sin_le f f'
  have h2 := Real.abs_cos_sub_cos_le f f'
  fin_cases j
  · change |Real.sin f * cc y - Real.sin f' * cc y| ≤ _
    rw [← sub_mul, mul_comm]; exact (mul4 (cc_le y)).trans h1
  · change |Real.sin f * ss y - Real.sin f' * ss y| ≤ _
    rw [← sub_mul, mul_comm]; exact (mul4 (ss_le y)).trans h1
  · exact h2
theorem UU_le (f : ℝ) (y : Sp3) (j : Fin 3) : |UU f y j| ≤ 1 := by
  fin_cases j
  · exact (mul4 (Real.abs_sin_le_one f)).trans (cc_le y)
  · exact (mul4 (Real.abs_sin_le_one f)).trans (ss_le y)
  · exact Real.abs_cos_le_one f
theorem dU_zero (y : Sp3) (i j : Fin 3) : dU 0 0 0 y i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [dU, nu, tau]
theorem dU_le (f p0 p1 : ℝ) {y : Sp3} (hy : 0 < RR y) (i j : Fin 3) : |dU f p0 p1 y i j| ≤ |p0| + |p1| + |Real.sin f / RR y| := by
  have c1 := cc_le y
  have s1 := ss_le y
  have cf := Real.abs_cos_le_one f
  have sf' : |-Real.sin f| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one f
  have ns : |-ss y| ≤ 1 := by rwa [abs_neg]
  have one2 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun ha hb => (mul4 ha).trans hb
  set t := Real.sin f / RR y
  have F : ∀ w v u : ℝ, |w| ≤ 1 → |v| ≤ 1 → |u| ≤ 1 → |w * p0 + v * p1 + u * t| ≤ |p0| + |p1| + |t| := by
    intro w v u h1 h2 h3
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (mul4 h1) (mul4 h2))) (mul4 h3))
  have z : |(0:ℝ)| ≤ 1 := by simp
  fin_cases i <;> fin_cases j
  · convert F (cc y * (Real.cos f * cc y)) 0 (ss y * ss y) (one2 c1 (one2 cf c1)) z (one2 s1 s1) using 2
    simp [dU, nu, tau]; ring
  · convert F (cc y * (Real.cos f * ss y)) 0 (-ss y * cc y) (one2 c1 (one2 cf s1)) z (one2 ns c1) using 2
    simp [dU, nu, tau]; ring
  · convert F (cc y * -Real.sin f) 0 0 (one2 c1 sf') z z using 2
    simp [dU, nu, tau]; ring
  · convert F (ss y * (Real.cos f * cc y)) 0 (-ss y * cc y) (one2 s1 (one2 cf c1)) z (one2 ns c1) using 2
    simp [dU, nu, tau]; ring
  · convert F (ss y * (Real.cos f * ss y)) 0 (cc y * cc y) (one2 s1 (one2 cf s1)) z (one2 c1 c1) using 2
    simp [dU, nu, tau]; ring
  · convert F (ss y * -Real.sin f) 0 0 (one2 s1 sf') z z using 2
    simp [dU, nu, tau]; ring
  · convert F 0 (Real.cos f * cc y) 0 z (one2 cf c1) z using 2
    simp [dU, nu, tau]; ring
  · convert F 0 (Real.cos f * ss y) 0 z (one2 cf s1) z using 2
    simp [dU, nu, tau]; ring
  · convert F 0 (-Real.sin f) 0 z sf' z using 2
    simp [dU, nu, tau]; ring

/-! cutoff at the axis -/
noncomputable def eta (k : ℕ) (r : ℝ) : ℝ := Real.smoothTransition ((k + 1) * r - 1)
theorem eta_cd (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (eta k) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem eta_zero {k : ℕ} {r : ℝ} (h : (k + 1) * r ≤ 1) : eta k r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem eta_one {k : ℕ} {r : ℝ} (h : 2 ≤ (k + 1) * r) : eta k r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem eta_bd (k : ℕ) (r : ℝ) : 0 ≤ eta k r ∧ eta k r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem st_deriv_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C ∧
    (t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0) := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  have hz : ∀ t, (t < 0 ∨ 1 < t) → deriv Real.smoothTransition t = 0 := by
    rintro t (h | h)
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h] with s hs using Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [lt_mem_nhds h] with s hs using Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [this.deriv_eq]; simp
  refine ⟨max C 0, le_max_right _ _, fun t => ⟨?_, hz t⟩⟩
  by_cases h : t ∈ Icc (0:ℝ) 1
  · exact (hC t h).trans (le_max_left _ _)
  · rw [hz t (by by_contra hn; push_neg at hn; exact h hn)]; simp

theorem eta_deriv (k : ℕ) (r : ℝ) : deriv (eta k) r = (k + 1) * deriv Real.smoothTransition ((k + 1) * r - 1) := by
  have h1 : HasDerivAt (fun r : ℝ => ((k:ℝ) + 1) * r - 1) ((k:ℝ) + 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((k:ℝ) + 1)).sub_const 1
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero ((k + 1) * r - 1)).hasDerivAt.comp r h1
  change deriv (Real.smoothTransition ∘ _) r = _
  rw [h2.deriv]; ring

/-- the slab near the axis has measure `≤ 4/(k+1)²` (times 2) -/
theorem slab (k : ℕ) : (mm {x | x.1 ≤ 2 / ((k:ℝ) + 1)}).toReal ≤ 8 / ((k:ℝ) + 1)^2 := by
  have hk : (0:ℝ) < k + 1 := by positivity
  have hm : MeasurableSet {x : X | x.1 ≤ 2 / ((k:ℝ) + 1)} := measurableSet_le measurable_fst measurable_const
  have h1 : mm {x | x.1 ≤ 2 / ((k:ℝ) + 1)} ≤ ENNReal.ofReal (8 / ((k:ℝ) + 1)^2) := by
    rw [mm, withDensity_apply _ hm, Measure.restrict_restrict hm]
    calc ∫⁻ x in {x : X | x.1 ≤ 2 / ((k:ℝ) + 1)} ∩ PP, ENNReal.ofReal x.1
        ≤ ∫⁻ x in Ioc (0:ℝ) (2 / (k + 1)) ×ˢ Ioo (-1:ℝ) 1, ENNReal.ofReal (2 / ((k:ℝ) + 1)) := by
          refine (setLIntegral_mono' (hm.inter PP_open.measurableSet) fun x hx => ENNReal.ofReal_le_ofReal hx.1).trans ?_
          exact lintegral_mono_set fun x hx => ⟨⟨hx.2.1.1, hx.1⟩, hx.2.2⟩
      _ = _ := by
          rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
            ← ENNReal.ofReal_mul (by simp; positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; norm_num
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

theorem cut_lim {g : X → ℝ} (hg : MemLp g 2 mm) :
    Tendsto (fun k : ℕ => ∫ x, |deriv (eta k) x.1 * g x| ∂mm) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := st_deriv_bd
  let A : ℕ → Set X := fun k => {x | x.1 ≤ 2 / ((k:ℝ) + 1)}
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le measurable_fst measurable_const
  have hsq := hg.integrable_sq
  -- tail
  have tail : Tendsto (fun k : ℕ => ∫ x in A k, g x ^ 2 ∂mm) atTop (𝓝 0) := by
    have h1 : ∀ k : ℕ, ∫ x in A k, g x ^ 2 ∂mm = ∫ x, (A k).indicator (fun x => g x ^ 2) x ∂mm := fun k =>
      (integral_indicator (hAm k)).symm
    simp_rw [h1]
    rw [← integral_zero X ℝ (μ := mm)]
    refine tendsto_integral_of_dominated_convergence (fun x => g x ^ 2) (fun k => (hsq.indicator (hAm k)).1) hsq ?_ ?_
    · intro k; refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)]
      exact indicator_le_self' (fun _ _ => sq_nonneg _) x
    · filter_upwards [mm_ae] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hx1 := PP_pos x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / x.1)
      filter_upwards [eventually_ge_atTop N] with k hk
      refine (indicator_of_notMem ?_ _).symm
      intro hmem
      have h2 : x.1 ≤ 2 / ((k:ℝ) + 1) := hmem
      have h3 : (N:ℝ) ≤ k := by exact_mod_cast hk
      rw [le_div_iff₀ (by positivity)] at h2
      rw [div_lt_iff₀ hx1] at hN
      nlinarith
  have bound : ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, ∫ x, |deriv (eta k) x.1 * g x| ∂mm ≤ C * (8 * δ + (1 / δ) * ∫ x in A k, g x ^ 2 ∂mm) := by
    intro δ hδ k
    have hk : (0:ℝ) < k + 1 := by positivity
    have hp : ∀ᵐ x ∂mm, |deriv (eta k) x.1 * g x| ≤ (A k).indicator (fun x => C * (δ * ((k:ℝ) + 1)^2 + (1 / δ) * g x ^ 2)) x := by
      refine Eventually.of_forall fun x => ?_
      rw [eta_deriv]
      by_cases hx : x ∈ A k
      · rw [indicator_of_mem hx, abs_mul, abs_mul, abs_of_pos hk]
        have h1 := (hC ((k + 1) * x.1 - 1)).1
        have h2 : ((k:ℝ) + 1) * |g x| ≤ δ * ((k:ℝ) + 1)^2 + (1 / δ) * g x ^ 2 := by
          have h3 : 0 ≤ (δ * ((k:ℝ) + 1) - |g x|)^2 / δ := by positivity
          have h4 : (δ * ((k:ℝ) + 1) - |g x|)^2 / δ = δ * ((k:ℝ) + 1)^2 + (1 / δ) * g x ^ 2 - 2 * (((k:ℝ) + 1) * |g x|) := by
            rw [← sq_abs (g x)]; field_simp; ring
          have h5 : 0 ≤ ((k:ℝ) + 1) * |g x| := by positivity
          linarith
        calc ((k:ℝ) + 1) * |deriv Real.smoothTransition ((k + 1) * x.1 - 1)| * |g x| =
            |deriv Real.smoothTransition ((k + 1) * x.1 - 1)| * (((k:ℝ) + 1) * |g x|) := by ring
          _ ≤ C * (δ * ((k:ℝ) + 1)^2 + (1 / δ) * g x ^ 2) := mul_le_mul h1 h2 (by positivity) hC0
      · rw [indicator_of_notMem hx]
        have h1 : 2 / ((k:ℝ) + 1) < x.1 := not_le.1 hx
        rw [div_lt_iff₀ hk] at h1
        rw [(hC _).2 (Or.inr (by linarith))]; simp
    have hint : Integrable (fun x => C * (δ * ((k:ℝ) + 1)^2 + (1 / δ) * g x ^ 2)) mm :=
      ((integrable_const _).add (hsq.const_mul _)).const_mul C
    have hm : AEStronglyMeasurable (fun x => |deriv (eta k) x.1 * g x|) mm :=
      ((((eta_cd k (n := 1)).continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable.mul hg.1).norm
    refine (integral_mono_ae ((hint.indicator (hAm k)).mono' hm (hp.mono fun x hx => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hx)) (hint.indicator (hAm k)) hp).trans ?_
    rw [integral_indicator (hAm k), integral_const_mul, integral_add (integrable_const _) (hsq.const_mul _).integrableOn,
      setIntegral_const, integral_const_mul, measureReal_def, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC0
    calc _ ≤ 8 / ((k:ℝ) + 1)^2 * (δ * ((k:ℝ) + 1)^2) := mul_le_mul_of_nonneg_right (slab k) (by positivity)
      _ = 8 * δ := by field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (32 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 := (tail.const_mul (C * (1 / δ)))
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
  have h2 := bound δ hδ0 k
  have h3 := hN k hk
  have h4 : C * (8 * δ) ≤ ε / 4 := by
    have : (C + 1) * (8 * δ) = ε / 4 := by rw [hδ]; field_simp; norm_num
    nlinarith
  have : C * (8 * δ + 1 / δ * ∫ x in A k, g x ^ 2 ∂mm) = C * (8 * δ) + C * (1 / δ) * ∫ x in A k, g x ^ 2 ∂mm := by ring
  linarith
end HM
end HMRsec

section HMSsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem L1conv {G : ℕ → Lp E 2 mm} {h : Lp E 2 mm} (hG : Tendsto G atTop (𝓝 h)) :
    Tendsto (fun n => ∫ x, ‖G n x - h x‖ ∂mm) atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG
  have h1 : ∀ n, ∫ x, ‖G n x - h x‖ ∂mm = (eLpNorm (⇑(G n) - ⇑h) 1 mm).toReal := by
    intro n
    have := integral_norm_eq_lintegral_enorm (μ := mm) (f := fun x => G n x - h x) ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    rw [this, eLpNorm_one_eq_lintegral_enorm]
    rfl
  simp_rw [h1]
  have h2 : Tendsto (fun n => eLpNorm (⇑(G n) - ⇑h) 1 mm) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => eLpNorm (⇑(G n) - ⇑h) 2 mm * mm univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const hG (b := mm univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)) (Or.inr
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n => ?_
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2

noncomputable def ft (F : X → ℝ) (h : Lp E 2 mm) (x : X) : ℝ := F x - x.1 * h x 2
noncomputable def p0 (F : X → ℝ) (h : Lp E 2 mm) (x : X) : ℝ := fderiv ℝ F x (1,0) - h x 0
noncomputable def p1 (F : X → ℝ) (h : Lp E 2 mm) (x : X) : ℝ := fderiv ℝ F x (0,1) - h x 1
noncomputable def Ut (F : X → ℝ) (h : Lp E 2 mm) (y : Sp3) : Sp3 := UU (ft F h (pr y)) y
noncomputable def dUt (F : X → ℝ) (h : Lp E 2 mm) (y : Sp3) : Fin 3 → Sp3 :=
  dU (ft F h (pr y)) (p0 F h (pr y)) (p1 F h (pr y)) y

theorem cyl_ae : ∀ᵐ y ∂(volume.restrict Cyl), y ∈ Cyl := ae_restrict_mem Cyl_open.measurableSet
theorem cc_meas : Measurable cc := ((coord_cd 0 (n := 0)).continuous.measurable).div RR_cont.measurable
theorem ss_meas : Measurable ss := ((coord_cd 1 (n := 0)).continuous.measurable).div RR_cont.measurable

section
variable {F : X → ℝ} {h : Lp E 2 mm}

theorem ft_meas (hFm : AEStronglyMeasurable F mm) : AEStronglyMeasurable (ft F h) mm :=
  hFm.sub (measurable_fst.aestronglyMeasurable.mul (comp_meas (Lp.aestronglyMeasurable h) 2))
theorem lift_meas {g : X → ℝ} (hg : AEStronglyMeasurable g mm) : AEStronglyMeasurable (fun y => g (pr y)) (volume.restrict Cyl) :=
  hg.comp_quasiMeasurePreserving pr_qmp

theorem Ut_meas (hFm : AEStronglyMeasurable F mm) (j : Fin 3) :
    AEStronglyMeasurable (fun y => Ut F h y j) (volume.restrict Cyl) := by
  have hf := lift_meas (ft_meas (h := h) hFm)
  fin_cases j
  · exact (Real.continuous_sin.comp_aestronglyMeasurable hf).mul cc_meas.aestronglyMeasurable
  · exact (Real.continuous_sin.comp_aestronglyMeasurable hf).mul ss_meas.aestronglyMeasurable
  · exact Real.continuous_cos.comp_aestronglyMeasurable hf

theorem dU_meas {f p q : X → ℝ} (hf : AEStronglyMeasurable f mm) (hp : AEStronglyMeasurable p mm) (hq : AEStronglyMeasurable q mm) (i j : Fin 3) :
    AEStronglyMeasurable (fun y => dU (f (pr y)) (p (pr y)) (q (pr y)) y i j) (volume.restrict Cyl) := by
  have f1 := lift_meas hf
  have q0 := lift_meas hp
  have q1 := lift_meas hq
  have c := cc_meas.aestronglyMeasurable (μ := volume.restrict Cyl)
  have s := ss_meas.aestronglyMeasurable (μ := volume.restrict Cyl)
  have cf := Real.continuous_cos.comp_aestronglyMeasurable f1
  have sf := Real.continuous_sin.comp_aestronglyMeasurable f1
  have t := sf.div₀ (RR_cont.measurable.aestronglyMeasurable (μ := volume.restrict Cyl))
  fin_cases i <;> fin_cases j
  · exact ((c.mul q0).mul (cf.mul c)).sub ((s.mul t).mul s.neg)
  · exact ((c.mul q0).mul (cf.mul s)).sub ((s.mul t).mul c)
  · exact ((c.mul q0).mul sf.neg).sub ((s.mul t).mul aestronglyMeasurable_const)
  · exact ((s.mul q0).mul (cf.mul c)).add ((c.mul t).mul s.neg)
  · exact ((s.mul q0).mul (cf.mul s)).add ((c.mul t).mul c)
  · exact ((s.mul q0).mul sf.neg).add ((c.mul t).mul aestronglyMeasurable_const)
  · exact q1.mul (cf.mul c)
  · exact q1.mul (cf.mul s)
  · exact q1.mul sf.neg

theorem hp0L (hS : MemLp (Sp F) 2 mm) : MemLp (p0 F h) 2 mm := (comp_L2 hS 0).sub (comp_L2 (Lp.memLp h) 0)
theorem hp1L (hS : MemLp (Sp F) 2 mm) : MemLp (p1 F h) 2 mm := (comp_L2 hS 1).sub (comp_L2 (Lp.memLp h) 1)

/-- weak derivative, tests supported off the axis -/
theorem weakD_cyl (hF : ContDiffOn ℝ 1 F PP) (hS : MemLp (Sp F) 2 mm) (hh : h ∈ H PP mm)
    (hs1 : MemLp (fun x => Real.sin (ft F h x) / x.1) 2 mm)
    {ζ : Sp3 → ℝ} (hζ : ContDiff ℝ 1 ζ) (hs : HasCompactSupport ζ) (hsub : tsupport ζ ⊆ Cyl) (i j : Fin 3) :
    ∫ y in Cyl, ζ y * dUt F h y i j = - ∫ y in Cyl, fderiv ℝ ζ y (EuclideanSpace.single i 1) * Ut F h y j := by
  obtain ⟨φ, G, hφ, hGe, hGl, hae⟩ := exists_seq hh
  have hFm : AEStronglyMeasurable F mm := aem hF.continuousOn
  have P0L := hp0L (h := h) hS
  have P1L := hp1L (h := h) hS
  have hf := ft_meas (h := h) hFm
  let v : Sp3 := EuclideanSpace.single i 1
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hζ.continuous
  obtain ⟨M', hM'⟩ := (hs.fderiv_apply ℝ v).exists_bound_of_continuous ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  -- error functions
  let r : ℕ → X → ℝ := fun n x => (|Real.cos (F x - φ n x) - Real.cos (ft F h x)| + |Real.sin (F x - φ n x) - Real.sin (ft F h x)|) * (|p0 F h x| + |p1 F h x|)
  let e : ℕ → X → ℝ := fun n x => 3 * ‖G n x - h x‖ + r n x
  have hPi : Integrable (fun x => |p0 F h x| + |p1 F h x|) mm :=
    (P0L.integrable one_le_two).norm.add (P1L.integrable one_le_two).norm
  have hr0 : ∀ n x, 0 ≤ r n x := fun n x => by positivity
  have hrb : ∀ n x, ‖r n x‖ ≤ 4 * (|p0 F h x| + |p1 F h x|) := by
    intro n x
    rw [Real.norm_of_nonneg (hr0 n x)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have t : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |u - v| ≤ 2 := fun u v hu hv => (abs_sub _ _).trans (by linarith)
    linarith [t _ _ (Real.abs_cos_le_one (F x - φ n x)) (Real.abs_cos_le_one (ft F h x)),
      t _ _ (Real.abs_sin_le_one (F x - φ n x)) (Real.abs_sin_le_one (ft F h x))]
  have hFn : ∀ n, AEStronglyMeasurable (fun x => F x - φ n x) mm := fun n => hFm.sub (hφ n).1.continuous.aestronglyMeasurable
  have hrm : ∀ n, AEStronglyMeasurable (r n) mm := fun n =>
    (((Real.continuous_cos.comp_aestronglyMeasurable (hFn n)).sub (Real.continuous_cos.comp_aestronglyMeasurable hf)).norm.add
      ((Real.continuous_sin.comp_aestronglyMeasurable (hFn n)).sub (Real.continuous_sin.comp_aestronglyMeasurable hf)).norm).mul hPi.1
  have hri : ∀ n, Integrable (r n) mm := fun n => (hPi.const_mul 4).mono' (hrm n) (Eventually.of_forall (hrb n))
  have hGi : ∀ n, Integrable (fun x => ‖G n x - h x‖) mm := fun n =>
    (((Lp.memLp (G n)).sub (Lp.memLp h)).integrable one_le_two).norm
  have hei : ∀ n, Integrable (e n) mm := fun n => ((hGi n).const_mul 3).add (hri n)
  have hrl : Tendsto (fun n => ∫ x, r n x ∂mm) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := mm)]
    refine tendsto_integral_of_dominated_convergence _ hrm (hPi.const_mul 4) (fun n => Eventually.of_forall (hrb n)) ?_
    filter_upwards [hae, mm_ae] with x hx hxP
    have hx1 := (PP_pos x hxP).ne'
    have h2 : Tendsto (fun n => F x - φ n x) atTop (𝓝 (ft F h x)) := by
      have := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).tendsto _).comp hx
      refine ((this.const_mul x.1).const_sub (F x)).congr fun n => ?_
      simp [J]; field_simp
    have h3 := (((Real.continuous_cos.tendsto _).comp h2).sub_const (Real.cos (ft F h x))).abs
    have h4 := (((Real.continuous_sin.tendsto _).comp h2).sub_const (Real.sin (ft F h x))).abs
    have h5 := (h3.add h4).mul_const (|p0 F h x| + |p1 F h x|)
    simpa [Function.comp_def, r] using h5
  have hel : Tendsto (fun n => ∫ x, e n x ∂mm) atTop (𝓝 0) := by
    have := ((L1conv hGl).const_mul 3).add hrl
    rw [mul_zero, zero_add] at this
    refine this.congr fun n => ?_
    rw [integral_add ((hGi n).const_mul 3) (hri n), integral_const_mul]
  -- classical identity for each n
  have hcl : ∀ n, ∫ y in Cyl, ζ y * dU (F (pr y) - φ n (pr y)) (fderiv ℝ F (pr y) (1,0) - J (φ n) (pr y) 0) (fderiv ℝ F (pr y) (0,1) - J (φ n) (pr y) 1) y i j =
      - ∫ y in Cyl, fderiv ℝ ζ y v * UU (F (pr y) - φ n (pr y)) y j := by
    intro n
    have hFn : ContDiffOn ℝ 1 (F - φ n) PP := hF.sub (hφ n).1.contDiffOn
    refine Eq.trans ?_ (cyl_ibp hζ hs hsub (UU_cd hFn j) v)
    refine setIntegral_congr_fun Cyl_open.measurableSet fun y hy => ?_
    have h1 := UU_fderiv hFn hy i j
    have h2 := J_sub_on PP_open hF (hφ n).1.contDiffOn (show pr y ∈ PP from hy)
    simp only
    rw [h1, h2]; rfl
  -- differences
  have hae3 : ∀ n, ∀ᵐ y ∂(volume.restrict Cyl), G n (pr y) = J (φ n) (pr y) := fun n => pr_qmp.ae (hGe n)
  have key : ∀ n, ∀ y ∈ Cyl, G n (pr y) = J (φ n) (pr y) →
      |F (pr y) - φ n (pr y) - ft F h (pr y)| / RR y ≤ ‖G n (pr y) - h (pr y)‖ := by
    intro n y hy hG
    have hR := RR_pos hy
    have e1 : F (pr y) - φ n (pr y) - ft F h (pr y) = -(RR y * (J (φ n) (pr y) 2 - h (pr y) 2)) := by
      have : φ n (pr y) = RR y * J (φ n) (pr y) 2 := by simp [J, pr]; field_simp
      rw [this]; unfold ft; change F (pr y) - _ - (F (pr y) - RR y * h (pr y) 2) = _; ring
    rw [e1, abs_neg, abs_mul, abs_of_pos hR, mul_div_cancel_left₀ _ hR.ne', hG]
    exact E_comp_le (J (φ n) (pr y) - h (pr y)) 2
  have d1 : ∀ n, ∀ᵐ y ∂(volume.restrict Cyl), ‖ζ y * dU (F (pr y) - φ n (pr y)) (fderiv ℝ F (pr y) (1,0) - J (φ n) (pr y) 0) (fderiv ℝ F (pr y) (0,1) - J (φ n) (pr y) 1) y i j
      - ζ y * dUt F h y i j‖ ≤ M * e n (pr y) := by
    intro n
    filter_upwards [hae3 n, cyl_ae] with y hG hy
    rw [← mul_sub, norm_mul]
    refine mul_le_mul (hM y) ?_ (norm_nonneg _) hM0
    refine (dU_diff _ _ _ _ _ _ (RR_pos hy) i j).trans ?_
    have k := key n y hy hG
    have c0 := E_comp_le (G n (pr y) - h (pr y)) 0
    have c1 := E_comp_le (G n (pr y) - h (pr y)) 1
    rw [hG] at c0 c1 k
    simp only [PiLp.sub_apply] at c0 c1
    change _ ≤ 3 * ‖G n (pr y) - h (pr y)‖ + r n (pr y)
    have a0 : |fderiv ℝ F (pr y) (1,0) - J (φ n) (pr y) 0 - p0 F h (pr y)| ≤ ‖J (φ n) (pr y) - h (pr y)‖ := by
      unfold p0; rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact c0
    have a1 : |fderiv ℝ F (pr y) (0,1) - J (φ n) (pr y) 1 - p1 F h (pr y)| ≤ ‖J (φ n) (pr y) - h (pr y)‖ := by
      unfold p1; rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact c1
    rw [hG]
    have : r n (pr y) = (|Real.cos (F (pr y) - φ n (pr y)) - Real.cos (ft F h (pr y))| + |Real.sin (F (pr y) - φ n (pr y)) - Real.sin (ft F h (pr y))|) * (|p0 F h (pr y)| + |p1 F h (pr y)|) := rfl
    rw [this]; linarith
  have d2 : ∀ n, ∀ᵐ y ∂(volume.restrict Cyl), ‖fderiv ℝ ζ y v * UU (F (pr y) - φ n (pr y)) y j - fderiv ℝ ζ y v * Ut F h y j‖ ≤ M' * e n (pr y) := by
    intro n
    filter_upwards [hae3 n, cyl_ae] with y hG hy
    rw [← mul_sub, norm_mul]
    refine mul_le_mul (hM' y) ?_ (norm_nonneg _) hM0'
    refine (UU_diff _ _ y j).trans ?_
    have k := key n y hy hG
    have hR := RR_pos hy
    have hR1 : RR y < 1 := (show pr y ∈ PP from hy).1.2
    rw [div_le_iff₀ hR] at k
    have := hr0 n (pr y)
    change _ ≤ 3 * ‖G n (pr y) - h (pr y)‖ + r n (pr y)
    nlinarith [norm_nonneg (G n (pr y) - h (pr y))]
  have iU : Integrable (fun y => fderiv ℝ ζ y v * Ut F h y j) (volume.restrict Cyl) := by
    refine Integrable.mono' (((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)).norm.restrict
      (((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable.mul (Ut_meas hFm j)) (Eventually.of_forall fun y => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (UU_le _ _ _)
  have idU : Integrable (fun y => ζ y * dUt F h y i j) (volume.restrict Cyl) := by
    have hb : Integrable (fun x => M * (|p0 F h x| + |p1 F h x| + |Real.sin (ft F h x) / x.1|)) mm :=
      (hPi.add (hs1.integrable one_le_two).norm).const_mul M
    refine (pr_int hb).mono' (hζ.continuous.aestronglyMeasurable.mul (dU_meas hf P0L.1 P1L.1 i j)) ?_
    filter_upwards [cyl_ae] with y hy
    rw [norm_mul]
    exact mul_le_mul (hM y) (dU_le _ _ _ (RR_pos hy) i j) (norm_nonneg _) hM0
  have pass : ∀ (A : ℕ → Sp3 → ℝ) (A' : Sp3 → ℝ) (C : ℝ), Integrable A' (volume.restrict Cyl) → (∀ n, AEStronglyMeasurable (A n) (volume.restrict Cyl)) →
      (∀ n, ∀ᵐ y ∂(volume.restrict Cyl), ‖A n y - A' y‖ ≤ C * e n (pr y)) → Tendsto (fun n => ∫ y in Cyl, A n y) atTop (𝓝 (∫ y in Cyl, A' y)) := by
    intro A A' C hA' hAm hd
    have ie : ∀ n, Integrable (fun y => C * e n (pr y)) (volume.restrict Cyl) := fun n => (pr_int (hei n)).const_mul C
    have id : ∀ n, Integrable (fun y => A n y - A' y) (volume.restrict Cyl) := fun n => (ie n).mono' ((hAm n).sub hA'.1) (hd n)
    have iA : ∀ n, Integrable (A n) (volume.restrict Cyl) := fun n => ((id n).add hA').congr (Eventually.of_forall fun y => by simp)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl : Tendsto (fun n => C * ((th univ).toReal * ∫ x, e n x ∂mm)) atTop (𝓝 0) := by
      simpa using (hel.const_mul (th univ).toReal).const_mul C
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hl
    rw [← integral_sub (iA n) hA', ← pr_integral (hei n).1, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (ie n) (hd n)
  have hJm : ∀ n, AEStronglyMeasurable (fun x => J (φ n) x) mm := fun n => (J_meas (hφ n)).aestronglyMeasurable
  have l1 := pass (fun n y => ζ y * dU (F (pr y) - φ n (pr y)) (fderiv ℝ F (pr y) (1,0) - J (φ n) (pr y) 0) (fderiv ℝ F (pr y) (0,1) - J (φ n) (pr y) 1) y i j)
    _ M idU (fun n => hζ.continuous.aestronglyMeasurable.mul (dU_meas (f := fun x => F x - φ n x) (p := fun x => fderiv ℝ F x (1,0) - J (φ n) x 0)
      (q := fun x => fderiv ℝ F x (0,1) - J (φ n) x 1) (hFn n) ((comp_meas hS.1 0).sub (comp_meas (hJm n) 0)) ((comp_meas hS.1 1).sub (comp_meas (hJm n) 1)) i j)) d1
  have UUm : ∀ n, AEStronglyMeasurable (fun y => UU (F (pr y) - φ n (pr y)) y j) (volume.restrict Cyl) := by
    intro n
    have hf := lift_meas (hFn n)
    fin_cases j
    · exact (Real.continuous_sin.comp_aestronglyMeasurable hf).mul cc_meas.aestronglyMeasurable
    · exact (Real.continuous_sin.comp_aestronglyMeasurable hf).mul ss_meas.aestronglyMeasurable
    · exact Real.continuous_cos.comp_aestronglyMeasurable hf
  have l2 := pass (fun n y => fderiv ℝ ζ y v * UU (F (pr y) - φ n (pr y)) y j)
    _ M' iU (fun n => ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable.mul (UUm n)) d2
  exact tendsto_nhds_unique (l1.congr hcl) l2.neg
end
end HM
end HMSsec

section HMTsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem etaR_cd (k : ℕ) : ContDiff ℝ 1 (fun y : Sp3 => eta k (RR y)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : RR y = 0
  · have h1 : ∀ᶠ z in 𝓝 y, RR z < 1 / ((k:ℝ) + 1) := (RR_cont.tendsto y).eventually (gt_mem_nhds (by rw [hy]; positivity))
    have : (fun y : Sp3 => eta k (RR y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h1] with z hz
      refine eta_zero ?_
      rw [lt_div_iff₀ (by positivity)] at hz; linarith
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ 1 RR y := by
      refine ContDiffAt.sqrt (((coord_cd 0).pow 2).add ((coord_cd 1).pow 2)).contDiffAt ?_
      intro h0; exact hy (by unfold RR; change √(y 0 ^ 2 + y 1 ^ 2) = 0; rw [show y 0 ^ 2 + y 1 ^ 2 = 0 from h0, Real.sqrt_zero])
    exact ((eta_cd k (n := 1)).contDiffAt).comp y h1

theorem etaR_fd (k : ℕ) {y : Sp3} (hy : y ∈ Cyl) (i : Fin 3) :
    |fderiv ℝ (fun y : Sp3 => eta k (RR y)) y (EuclideanSpace.single i 1)| ≤ |deriv (eta k) (RR y)| := by
  obtain ⟨L, h1, h2⟩ := RR_fd hy
  have h3 : HasDerivAt (eta k) (deriv (eta k) (RR y)) (RR y) :=
    ((eta_cd k (n := 1)).differentiable one_ne_zero (RR y)).hasDerivAt
  have h4 := h3.comp_hasFDerivAt y h1
  rw [show fderiv ℝ (fun y : Sp3 => eta k (RR y)) y = _ from h4.fderiv]
  change |deriv (eta k) (RR y) * L _| ≤ _
  rw [abs_mul, h2]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have c1 := cc_le y; have s1 := ss_le y
  fin_cases i <;> simp [c1, s1]

theorem ball_sub {y : Sp3} (hy : y ∈ Metric.ball (0 : Sp3) 1) : RR y < 1 ∧ y 2 ∈ Ioo (-1:ℝ) 1 := by
  have h1 : ‖y‖ < 1 := by simpa using hy
  have h2 : ‖y‖^2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have h3 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < 1 := by rw [← h2]; nlinarith [norm_nonneg y]
  refine ⟨?_, abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]) (by norm_num))⟩
  unfold RR; rw [Real.sqrt_lt' one_pos]; nlinarith [sq_nonneg (y 2)]
theorem ball_cyl {y : Sp3} (hy : y ∈ Metric.ball (0 : Sp3) 1) (h0 : 0 < RR y) : y ∈ Cyl :=
  ⟨⟨h0, (ball_sub hy).1⟩, (ball_sub hy).2⟩

theorem cut_supp (k : ℕ) {ψ : Sp3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Metric.ball 0 1) :
    ContDiff ℝ 1 (fun y => eta k (RR y) * ψ y) ∧ HasCompactSupport (fun y => eta k (RR y) * ψ y) ∧
    tsupport (fun y => eta k (RR y) * ψ y) ⊆ Cyl := by
  refine ⟨(etaR_cd k).mul hψ, hs.mul_left, ?_⟩
  have hcl : IsClosed (tsupport ψ ∩ {y : Sp3 | 1 / ((k:ℝ) + 1) ≤ RR y}) :=
    (isClosed_tsupport ψ).inter (isClosed_le continuous_const RR_cont)
  have : tsupport (fun y => eta k (RR y) * ψ y) ⊆ tsupport ψ ∩ {y : Sp3 | 1 / ((k:ℝ) + 1) ≤ RR y} := by
    refine closure_minimal (fun y hy => ⟨subset_tsupport _ fun h0 => hy (by simp [h0]), ?_⟩) hcl
    by_contra hn
    have hn' : RR y < 1 / ((k:ℝ) + 1) := not_le.1 hn
    rw [lt_div_iff₀ (by positivity)] at hn'
    exact hy (by simp only; rw [eta_zero (by linarith), zero_mul])
  intro y hy
  obtain ⟨h1, h2⟩ := this hy
  exact ball_cyl (hsub h1) (lt_of_lt_of_le (by positivity) h2)

theorem cut3 {G : Sp3 → ℝ} (hG : IntegrableOn G Cyl) :
    Tendsto (fun k : ℕ => ∫ y in Cyl, eta k (RR y) * G y) atTop (𝓝 (∫ y in Cyl, G y)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => ‖G y‖)
    (fun k => (etaR_cd k).continuous.aestronglyMeasurable.mul hG.1) hG.norm (fun k => Eventually.of_forall fun y => ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (eta_bd k _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (eta_bd k _).2
  · filter_upwards [ae_restrict_mem Cyl_open.measurableSet] with y hy
    have hR := RR_pos hy
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / RR y)
    filter_upwards [eventually_ge_atTop N] with k hk
    have h3 : (N:ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ hR] at hN
    rw [eta_one (by nlinarith), one_mul]
end HM
end HMTsec

section HMVsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM
section
variable {F : X → ℝ} {h : Lp E 2 mm}

theorem dUt_int (hF : ContDiffOn ℝ 1 F PP) (hS : MemLp (Sp F) 2 mm)
    (hs1 : MemLp (fun x => Real.sin (ft F h x) / x.1) 2 mm) (i j : Fin 3) :
    MemLp (fun y => dUt F h y i j) 2 (volume.restrict Cyl) := by
  have hb : MemLp (fun x => |p0 F h x| + |p1 F h x| + |Real.sin (ft F h x) / x.1|) 2 mm :=
    ((hp0L hS).norm.add (hp1L hS).norm).add hs1.norm
  refine (pr_memLp hb).of_le (dU_meas (ft_meas (aem hF.continuousOn)) (hp0L hS).1 (hp1L hS).1 i j) ?_
  filter_upwards [cyl_ae] with y hy
  exact (dU_le _ _ _ (RR_pos hy) i j).trans (le_abs_self _)

/-- weak derivative, all tests in the ball -/
theorem weakD_ball (hF : ContDiffOn ℝ 1 F PP) (hS : MemLp (Sp F) 2 mm) (hh : h ∈ H PP mm)
    (hs1 : MemLp (fun x => Real.sin (ft F h x) / x.1) 2 mm)
    {ψ : Sp3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Metric.ball 0 1) (i j : Fin 3) :
    ∫ y in Cyl, ψ y * dUt F h y i j = - ∫ y in Cyl, fderiv ℝ ψ y (EuclideanSpace.single i 1) * Ut F h y j := by
  have hFm : AEStronglyMeasurable F mm := aem hF.continuousOn
  let v : Sp3 := EuclideanSpace.single i 1
  haveI : IsFiniteMeasure (volume.restrict Cyl) := by
    rw [← Pol_mp.map_eq]; unfold nn; infer_instance
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hψ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have i1 : IntegrableOn (fun y => ψ y * dUt F h y i j) Cyl :=
    ((dUt_int hF hS hs1 i j).integrable one_le_two).bdd_mul hψ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have hdc : Continuous fun y => fderiv ℝ ψ y v := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i2 : IntegrableOn (fun y => fderiv ℝ ψ y v * Ut F h y j) Cyl := by
    refine Integrable.mono' (hdc.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)).norm.restrict
      (hdc.aestronglyMeasurable.mul (Ut_meas hFm j)) (Eventually.of_forall fun y => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (UU_le _ _ _)
  have l1 := cut3 i1
  have l2 := cut3 i2
  -- error term
  have hone : MemLp (fun _ : X => (1:ℝ)) 2 mm := memLp_const 1
  have l3 : Tendsto (fun k : ℕ => ∫ y in Cyl, fderiv ℝ (fun y : Sp3 => eta k (RR y)) y v * ψ y * Ut F h y j) atTop (𝓝 0) := by
    have hz := ((cut_lim hone).const_mul (th univ).toReal).const_mul M
    rw [mul_zero, mul_zero] at hz
    refine squeeze_zero_norm (fun k => ?_) hz
    have hcm : AEStronglyMeasurable (fun x : X => |deriv (eta k) x.1 * 1|) mm :=
      ((((eta_cd k (n := 1)).continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable.mul aestronglyMeasurable_const).norm
    obtain ⟨C, hC⟩ : ∃ C, ∀ x : X, |deriv (eta k) x.1| ≤ C := by
      obtain ⟨C, _, hC⟩ := st_deriv_bd
      exact ⟨(k + 1) * C, fun x => by rw [eta_deriv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < k + 1)]; exact mul_le_mul_of_nonneg_left (hC _).1 (by positivity)⟩
    have hci : Integrable (fun x : X => |deriv (eta k) x.1 * 1|) mm :=
      Integrable.of_bound hcm C (Eventually.of_forall fun x => by simpa using hC x)
    rw [← pr_integral hcm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((pr_int hci).const_mul M) ?_
    filter_upwards [cyl_ae] with y hy
    have e1 := etaR_fd k hy i
    rw [norm_mul, norm_mul, mul_one]
    calc _ ≤ |deriv (eta k) (RR y)| * M * 1 := by
          refine mul_le_mul (mul_le_mul e1 (hM y) (norm_nonneg _) (abs_nonneg _)) (UU_le _ _ _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_one, mul_comm]; rfl
  have hk : ∀ k : ℕ, ∫ y in Cyl, eta k (RR y) * (ψ y * dUt F h y i j) = -((∫ y in Cyl, fderiv ℝ (fun y : Sp3 => eta k (RR y)) y v * ψ y * Ut F h y j) +
      ∫ y in Cyl, eta k (RR y) * (fderiv ℝ ψ y v * Ut F h y j)) := by
    intro k
    obtain ⟨c1, c2, c3⟩ := cut_supp k hψ hs hsub
    have hw := weakD_cyl hF hS hh hs1 c1 c2 c3 i j
    have hdc' : Continuous fun y => fderiv ℝ (fun y : Sp3 => eta k (RR y)) y v := ((etaR_cd k).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have j1 : IntegrableOn (fun y => fderiv ℝ (fun y : Sp3 => eta k (RR y)) y v * ψ y * Ut F h y j) Cyl := by
      refine Integrable.mono' ((hdc'.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left).norm.restrict
        ((hdc'.mul hψ.continuous).aestronglyMeasurable.mul (Ut_meas hFm j)) (Eventually.of_forall fun y => ?_)
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (UU_le _ _ _)
    have j2 : IntegrableOn (fun y => eta k (RR y) * (fderiv ℝ ψ y v * Ut F h y j)) Cyl :=
      i2.bdd_mul (etaR_cd k).continuous.aestronglyMeasurable (c := 1) (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (eta_bd k _).1]; exact (eta_bd k _).2)
    rw [← integral_add j1 j2]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) (hw.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun y => ?_))))
    · simp only; ring
    · simp only
      rw [fderiv_fun_mul ((etaR_cd k).differentiable one_ne_zero y) (hψ.differentiable one_ne_zero y)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  have := (l3.add l2).neg
  rw [zero_add] at this
  exact tendsto_nhds_unique (l1.congr hk) this
end
end HM
end HMVsec

section HMW0sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

theorem E_alg {c s Cf Sf r e e' p q a b w00 w01 w02 w10 w11 w12 w20 w21 w22 w23 : ℝ} (h : Cf^2 + Sf^2 = 1) :
    p * (Cf * (e' * (c * a + s * b) + e * (c * (c * w00 + s * w10) + s * (c * w01 + s * w11)))
        - Sf * (e' * w20 + e * (c * w02 + s * w12)) - p * (Sf * (e * (c * a + s * b)) + Cf * (e * w20)))
    + q * (Cf * (e * (c * w21 + s * w22)) - Sf * (e * w23) - q * (Sf * (e * (c * a + s * b)) + Cf * (e * w20)))
    + (2 * Sf * Cf / 2 / r) * ((Cf * (e * (c * a + s * b)) - Sf * (e * w20)) / r) =
    e * ((p * (Cf * (c * (c * w00 + s * w10) + s * (c * w01 + s * w11)) - Sf * (c * w02 + s * w12))
        + (Sf / r) * (-s * (-s * w00 + c * w10) + c * (-s * w01 + c * w11)) + q * (Cf * (c * w21 + s * w22) - Sf * w23))
        - (p^2 + q^2 + (Sf / r)^2) * (Sf * (c * a + s * b) + Cf * w20))
    + p * e' * (Cf * (c * a + s * b) - Sf * w20)
    - (e * (Sf / r) * (-s * (-s * w00 + c * w10) + c * (-s * w01 + c * w11)) - e * Sf / r^2 * (c * a + s * b)) := by
  linear_combination (e * Sf * (c * a + s * b) / r^2) * h

/-- slice of `Pol` as a linear map -/
noncomputable def PL (θ : ℝ) : X →L[ℝ] Sp3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[Real.cos θ, Real.sin θ, 0] : Sp3) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0, 0, 1] : Sp3)
theorem PL_eq (θ : ℝ) (x : X) : PL θ x = Pol (x, θ) := by
  ext i; fin_cases i <;> simp [PL, Pol]

theorem Pol_tst (k : ℕ) (θ : ℝ) {g : Sp3 → ℝ} (hg : ContDiff ℝ 1 g) (hsub : tsupport g ⊆ Metric.ball 0 1) :
    Tst PP (fun x => eta k x.1 * g (Pol (x, θ))) := by
  have hc : Continuous fun x : X => Pol (x, θ) := Pol_cont.comp (by fun_prop)
  have hcd : ContDiff ℝ 1 fun x : X => g (Pol (x, θ)) := by
    have : (fun x : X => g (Pol (x, θ))) = g ∘ PL θ := by ext x; simp [PL_eq]
    rw [this]; exact hg.comp (PL θ).contDiff
  let K : Set X := {x | 1 / ((k:ℝ) + 1) ≤ x.1} ∩ (fun x : X => Pol (x, θ)) ⁻¹' tsupport g
  have hK : IsClosed K := (isClosed_le continuous_const continuous_fst).inter ((isClosed_tsupport g).preimage hc)
  have hKP : K ⊆ PP := by
    rintro x ⟨h1, h2⟩
    have h0 : 0 < x.1 := lt_of_lt_of_le (by positivity) h1
    have := ball_cyl (hsub h2) (by rw [show RR (Pol (x, θ)) = (pr (Pol (x, θ))).1 from rfl, pr_Pol h0.le]; exact h0)
    have h3 : pr (Pol (x, θ)) ∈ PP := this
    rwa [pr_Pol h0.le] at h3
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).of_isClosed_subset hK fun x hx => ?_
    have := hKP hx
    exact ⟨⟨this.1.1.le, this.1.2.le⟩, ⟨this.2.1.le, this.2.2.le⟩⟩
  have hsup : Function.support (fun x : X => eta k x.1 * g (Pol (x, θ))) ⊆ K := by
    intro x hx
    refine ⟨?_, subset_tsupport g fun h0 => hx (by simp only; rw [h0, mul_zero])⟩
    by_contra hn
    have hn' : x.1 < 1 / ((k:ℝ) + 1) := not_le.1 hn
    rw [lt_div_iff₀ (by positivity)] at hn'
    exact hx (by simp only; rw [eta_zero (by linarith), zero_mul])
  exact ⟨((eta_cd k (n := 1)).comp contDiff_fst).mul hcd, HasCompactSupport.of_support_subset_isCompact hKc hsup,
    (closure_minimal hsup hK).trans hKP⟩

/-- derivative of the slice test functions -/
theorem Pol_fd (k : ℕ) (θ : ℝ) {g : Sp3 → ℝ} (hg : ContDiff ℝ 1 g) (x : X) :
    fderiv ℝ (fun x : X => eta k x.1 * g (Pol (x, θ))) x (1,0) = deriv (eta k) x.1 * g (Pol (x, θ)) +
        eta k x.1 * (Real.cos θ * fderiv ℝ g (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.sin θ * fderiv ℝ g (Pol (x, θ)) (EuclideanSpace.single 1 1)) ∧
    fderiv ℝ (fun x : X => eta k x.1 * g (Pol (x, θ))) x (0,1) = eta k x.1 * fderiv ℝ g (Pol (x, θ)) (EuclideanSpace.single 2 1) := by
  have h1 : HasFDerivAt (fun x : X => eta k x.1) (deriv (eta k) x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (((eta_cd k (n := 1)).differentiable one_ne_zero x.1).hasDerivAt).comp_hasFDerivAt x hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : X => g (Pol (x, θ))) ((fderiv ℝ g (Pol (x, θ))).comp (PL θ)) x := by
    have h3 : HasFDerivAt g (fderiv ℝ g (Pol (x, θ))) (PL θ x) := by rw [PL_eq]; exact (hg.differentiable one_ne_zero _).hasFDerivAt
    have := h3.comp x (PL θ).hasFDerivAt
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [PL_eq]
  have h3 := (h1.fun_mul h2).fderiv
  have e0 : PL θ (1,0) = Real.cos θ • (EuclideanSpace.single 0 1 : Sp3) + Real.sin θ • (EuclideanSpace.single 1 1 : Sp3) := by
    ext i; fin_cases i <;> simp [PL]
  have e1 : PL θ (0,1) = (EuclideanSpace.single 2 1 : Sp3) := by
    ext i; fin_cases i <;> simp [PL]
  rw [h3]
  constructor
  · change eta k x.1 * fderiv ℝ g (Pol (x, θ)) (PL θ (1,0)) + g (Pol (x, θ)) * (deriv (eta k) x.1 * 1) = _
    rw [e0, map_add, map_smul, map_smul]; simp only [smul_eq_mul]; ring
  · change eta k x.1 * fderiv ℝ g (Pol (x, θ)) (PL θ (0,1)) + g (Pol (x, θ)) * (deriv (eta k) x.1 * 0) = _
    rw [e1]; ring

/-- integral over the circle -/
theorem circle_int {g0 g1 : Sp3 → ℝ} (h0 : ContDiff ℝ 1 g0) (h1 : ContDiff ℝ 1 g1) (x : X) :
    ∫ θ, (x.1 * (-Real.sin θ * (-Real.sin θ * fderiv ℝ g0 (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.cos θ * fderiv ℝ g0 (Pol (x, θ)) (EuclideanSpace.single 1 1))
        + Real.cos θ * (-Real.sin θ * fderiv ℝ g1 (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.cos θ * fderiv ℝ g1 (Pol (x, θ)) (EuclideanSpace.single 1 1)))
      - (Real.cos θ * g0 (Pol (x, θ)) + Real.sin θ * g1 (Pol (x, θ)))) ∂th = 0 := by
  have hPc : Continuous fun θ : ℝ => Pol (x, θ) := Pol_cont.comp (by fun_prop)
  have hP : ∀ θ, HasDerivAt (fun θ : ℝ => Pol (x, θ)) (x.1 • (-Real.sin θ • (EuclideanSpace.single 0 1 : Sp3) + Real.cos θ • (EuclideanSpace.single 1 1 : Sp3))) θ := by
    intro θ
    have e : (fun θ : ℝ => Pol (x, θ)) = fun θ => (x.1 * Real.cos θ) • (EuclideanSpace.single 0 1 : Sp3) + (x.1 * Real.sin θ) • (EuclideanSpace.single 1 1 : Sp3)
        + x.2 • (EuclideanSpace.single 2 1 : Sp3) := by
      ext t i; fin_cases i <;> simp [Pol]
    rw [e]
    have := (((((Real.hasDerivAt_cos θ).const_mul x.1).smul_const (EuclideanSpace.single 0 1 : Sp3)).add
      (((Real.hasDerivAt_sin θ).const_mul x.1).smul_const (EuclideanSpace.single 1 1 : Sp3))).add_const (x.2 • (EuclideanSpace.single 2 1 : Sp3)))
    refine this.congr_deriv ?_
    rw [smul_add, smul_smul, smul_smul]
  have hg : ∀ {g : Sp3 → ℝ}, ContDiff ℝ 1 g → ∀ θ, HasDerivAt (fun θ => g (Pol (x, θ)))
      (x.1 * (-Real.sin θ * fderiv ℝ g (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.cos θ * fderiv ℝ g (Pol (x, θ)) (EuclideanSpace.single 1 1))) θ := by
    intro g hg θ
    have := ((hg.differentiable one_ne_zero (Pol (x, θ))).hasFDerivAt).comp_hasDerivAt θ (hP θ)
    refine this.congr_deriv ?_
    rw [map_smul, map_add, map_smul, map_smul]; simp only [smul_eq_mul]
  have key : ∀ θ, HasDerivAt (fun θ => -Real.sin θ * g0 (Pol (x, θ)) + Real.cos θ * g1 (Pol (x, θ)))
      (x.1 * (-Real.sin θ * (-Real.sin θ * fderiv ℝ g0 (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.cos θ * fderiv ℝ g0 (Pol (x, θ)) (EuclideanSpace.single 1 1))
        + Real.cos θ * (-Real.sin θ * fderiv ℝ g1 (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.cos θ * fderiv ℝ g1 (Pol (x, θ)) (EuclideanSpace.single 1 1)))
      - (Real.cos θ * g0 (Pol (x, θ)) + Real.sin θ * g1 (Pol (x, θ)))) θ := by
    intro θ
    refine (((Real.hasDerivAt_sin θ).neg.fun_mul (hg h0 θ)).fun_add ((Real.hasDerivAt_cos θ).fun_mul (hg h1 θ))).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have cg : ∀ {g : Sp3 → ℝ}, ContDiff ℝ 1 g → ∀ v, Continuous fun θ => fderiv ℝ g (Pol (x, θ)) v := fun hg v =>
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hPc
  have hcont : Continuous fun θ => (x.1 * (-Real.sin θ * (-Real.sin θ * fderiv ℝ g0 (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.cos θ * fderiv ℝ g0 (Pol (x, θ)) (EuclideanSpace.single 1 1))
        + Real.cos θ * (-Real.sin θ * fderiv ℝ g1 (Pol (x, θ)) (EuclideanSpace.single 0 1) + Real.cos θ * fderiv ℝ g1 (Pol (x, θ)) (EuclideanSpace.single 1 1)))
      - (Real.cos θ * g0 (Pol (x, θ)) + Real.sin θ * g1 (Pol (x, θ)))) := by
    have a1 := cg h0 (EuclideanSpace.single 0 1); have a2 := cg h0 (EuclideanSpace.single 1 1)
    have a3 := cg h1 (EuclideanSpace.single 0 1); have a4 := cg h1 (EuclideanSpace.single 1 1)
    have a5 := h0.continuous.comp hPc; have a6 := h1.continuous.comp hPc
    have cs := Real.continuous_sin; have cc := Real.continuous_cos
    exact (continuous_const.mul ((cs.neg.mul ((cs.neg.mul a1).add (cc.mul a2))).add (cc.mul ((cs.neg.mul a3).add (cc.mul a4))))).sub
      ((cc.mul a5).add (cs.mul a6))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi) (fun θ _ => key θ) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at h
  refine h.trans ?_
  have hp : Pol (x, -Real.pi) = Pol (x, Real.pi) := by ext i; fin_cases i <;> simp [Pol]
  rw [hp]; simp
end HM
end HMW0sec

section HMWsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM

noncomputable def en (F : X → ℝ) (h : Lp E 2 mm) (x : X) : ℝ := p0 F h x ^ 2 + p1 F h x ^ 2 + (Real.sin (ft F h x) / x.1)^2
noncomputable def ei (i : Fin 3) : Sp3 := EuclideanSpace.single i 1
noncomputable def Lam (F : X → ℝ) (h : Lp E 2 mm) (g : Fin 3 → Sp3 → ℝ) (y : Sp3) : ℝ :=
  (∑ i, ∑ j, dUt F h y i j * fderiv ℝ (g j) y (ei i)) - en F h (pr y) * ∑ j, Ut F h y j * g j y

section
variable {F : X → ℝ} {h : Lp E 2 mm}

theorem en_int (hS : MemLp (Sp F) 2 mm) (hs1 : MemLp (fun x => Real.sin (ft F h x) / x.1) 2 mm) : Integrable (en F h) mm :=
  ((hp0L hS).integrable_sq.add (hp1L hS).integrable_sq).add hs1.integrable_sq

theorem Lam_int (hF : ContDiffOn ℝ 1 F PP) (hS : MemLp (Sp F) 2 mm)
    (hs1 : MemLp (fun x => Real.sin (ft F h x) / x.1) 2 mm) {g : Fin 3 → Sp3 → ℝ} (hg : ∀ j, ContDiff ℝ 1 (g j))
    (hs : ∀ j, HasCompactSupport (g j)) :
    IntegrableOn (fun y => ∑ i, ∑ j, dUt F h y i j * fderiv ℝ (g j) y (ei i)) Cyl ∧
    IntegrableOn (fun y => en F h (pr y) * ∑ j, Ut F h y j * g j y) Cyl := by
  haveI : IsFiniteMeasure (volume.restrict Cyl) := by
    rw [← Pol_mp.map_eq]; unfold nn; infer_instance
  have hFm : AEStronglyMeasurable F mm := aem hF.continuousOn
  constructor
  · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hdc : Continuous fun y => fderiv ℝ (g j) y (ei i) := ((hg j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨M, hM⟩ := ((hs j).fderiv_apply ℝ (ei i)).exists_bound_of_continuous hdc
    exact ((dUt_int hF hS hs1 i j).integrable one_le_two).mul_bdd hdc.aestronglyMeasurable (Eventually.of_forall hM)
  · have h1 : ∀ j, ∃ M, ∀ y, ‖g j y‖ ≤ M := fun j => (hs j).exists_bound_of_continuous (hg j).continuous
    choose M hM using h1
    refine (pr_int (en_int hS hs1)).mul_bdd (c := ∑ j, M j) ?_ (Eventually.of_forall fun y => ?_)
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (Ut_meas hFm j).mul (hg j).continuous.aestronglyMeasurable
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (UU_le _ _ _)).trans (hM j y)

/-- one cutoff -/
theorem weak_k (hF : ContDiffOn ℝ 1 F PP) (hS : MemLp (Sp F) 2 mm) (hh : h ∈ H PP mm)
    (hs1 : MemLp (fun x => Real.sin (ft F h x) / x.1) 2 mm)
    (hweak : ∀ k ∈ H PP mm, ∫ x, inner ℝ (!₂[p0 F h x, p1 F h x, Real.sin (2 * ft F h x) / 2 / x.1] : E) (k x) ∂mm = 0)
    {g : Fin 3 → Sp3 → ℝ} (hg : ∀ j, ContDiff ℝ 1 (g j)) (hs : ∀ j, HasCompactSupport (g j))
    (hsub : ∀ j, tsupport (g j) ⊆ Metric.ball 0 1) (k : ℕ) :
    ∫ y in Cyl, eta k (RR y) * Lam F h g y = - ∫ p, p0 F h p.1 * deriv (eta k) p.1.1 *
      (Real.cos (ft F h p.1) * (Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p)) - Real.sin (ft F h p.1) * g 2 (Pol p)) ∂nn := by
  have hFm : AEStronglyMeasurable F mm := aem hF.continuousOn
  have hfm := ft_meas (h := h) hFm
  have hbd : ∀ j, ∃ M, 0 ≤ M ∧ ∀ y, ‖g j y‖ ≤ M := fun j => by
    obtain ⟨M, hM⟩ := (hs j).exists_bound_of_continuous (hg j).continuous
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  choose M hM0 hM using hbd
  have hdc : ∀ j i, Continuous fun y => fderiv ℝ (g j) y (ei i) := fun j i => ((hg j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hbd' : ∀ j i, ∃ M, 0 ≤ M ∧ ∀ y, ‖fderiv ℝ (g j) y (ei i)‖ ≤ M := fun j i => by
    obtain ⟨M, hM⟩ := ((hs j).fderiv_apply ℝ (ei i)).exists_bound_of_continuous (hdc j i)
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  choose D hD0 hD using hbd'
  have hPm : Continuous Pol := Pol_cont
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : X × ℝ → X) nn mm := Measure.quasiMeasurePreserving_fst
  -- three pieces on `nn`
  let T1 : X × ℝ → ℝ := fun p => eta k (RR (Pol p)) * Lam F h g (Pol p)
  let T2 : X × ℝ → ℝ := fun p => p0 F h p.1 * deriv (eta k) p.1.1 *
      (Real.cos (ft F h p.1) * (Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p)) - Real.sin (ft F h p.1) * g 2 (Pol p))
  let Br : X × ℝ → ℝ := fun p => p.1.1 * (-Real.sin p.2 * (-Real.sin p.2 * fderiv ℝ (g 0) (Pol p) (ei 0) + Real.cos p.2 * fderiv ℝ (g 0) (Pol p) (ei 1))
        + Real.cos p.2 * (-Real.sin p.2 * fderiv ℝ (g 1) (Pol p) (ei 0) + Real.cos p.2 * fderiv ℝ (g 1) (Pol p) (ei 1)))
      - (Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p))
  let co : X → ℝ := fun x => eta k x.1 * Real.sin (ft F h x) / x.1^2
  let T3 : X × ℝ → ℝ := fun p => co p.1 * Br p
  have hBrc : Continuous Br := by
    have a1 := (hdc 0 0).comp hPm; have a2 := (hdc 0 1).comp hPm
    have a3 := (hdc 1 0).comp hPm; have a4 := (hdc 1 1).comp hPm
    have a5 := (hg 0).continuous.comp hPm; have a6 := (hg 1).continuous.comp hPm
    have cs : Continuous fun p : X × ℝ => Real.sin p.2 := by fun_prop
    have cc : Continuous fun p : X × ℝ => Real.cos p.2 := by fun_prop
    have c1 : Continuous fun p : X × ℝ => p.1.1 := by fun_prop
    exact (c1.mul ((cs.neg.mul ((cs.neg.mul a1).add (cc.mul a2))).add (cc.mul ((cs.neg.mul a3).add (cc.mul a4))))).sub
      ((cc.mul a5).add (cs.mul a6))
  have nnP : ∀ᵐ p ∂nn, p.1 ∈ PP := q1.ae mm_ae
  haveI : IsFiniteMeasure nn := by unfold nn; infer_instance
  obtain ⟨L1, L2⟩ := Lam_int hF hS hs1 hg hs
  have LI : IntegrableOn (Lam F h g) Cyl := L1.sub L2
  have LIe : IntegrableOn (fun y => eta k (RR y) * Lam F h g y) Cyl :=
    LI.bdd_mul (etaR_cd k).continuous.aestronglyMeasurable (c := 1) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (eta_bd k _).1]; exact (eta_bd k _).2)
  have i1 : Integrable T1 nn := Pol_mp.integrable_comp_of_integrable LIe
  have csm : AEStronglyMeasurable (fun p : X × ℝ => Real.sin (ft F h p.1)) nn :=
    (Real.continuous_sin.comp_aestronglyMeasurable hfm).comp_quasiMeasurePreserving q1
  have ccm : AEStronglyMeasurable (fun p : X × ℝ => Real.cos (ft F h p.1)) nn :=
    (Real.continuous_cos.comp_aestronglyMeasurable hfm).comp_quasiMeasurePreserving q1
  obtain ⟨C, hC0, hC⟩ := st_deriv_bd
  have hek : ∀ r, |deriv (eta k) r| ≤ (k + 1) * C := fun r => by
    rw [eta_deriv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < k + 1)]; exact mul_le_mul_of_nonneg_left (hC _).1 (by positivity)
  have hal : ∀ p : X × ℝ, |Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p)| ≤ M 0 + M 1 := fun p =>
    (abs_add_le _ _).trans (add_le_add ((mul4 (Real.abs_cos_le_one _)).trans (hM 0 _)) ((mul4 (Real.abs_sin_le_one _)).trans (hM 1 _)))
  have hg3 : ∀ p : X × ℝ, |Real.cos (ft F h p.1) * (Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p)) - Real.sin (ft F h p.1) * g 2 (Pol p)| ≤ M 0 + M 1 + M 2 := fun p =>
    (abs_sub _ _).trans (add_le_add ((mul4 (Real.abs_cos_le_one _)).trans (hal p)) ((mul4 (Real.abs_sin_le_one _)).trans (hM 2 _)))
  have i2 : Integrable T2 nn := by
    have h0 : Integrable (fun p : X × ℝ => p0 F h p.1) nn := ((hp0L (h := h) hS).integrable one_le_two).comp_fst th
    have hdm : Continuous fun p : X × ℝ => deriv (eta k) p.1.1 := ((eta_cd k (n := 1)).continuous_deriv le_rfl).comp (by fun_prop)
    have h1 := h0.mul_bdd (c := (k + 1) * C) hdm.aestronglyMeasurable (Eventually.of_forall fun p => hek p.1.1)
    refine h1.mul_bdd (c := M 0 + M 1 + M 2) ?_ (Eventually.of_forall hg3)
    have a0 := (hg 0).continuous.comp hPm; have a1 := (hg 1).continuous.comp hPm; have a2 := (hg 2).continuous.comp hPm
    have c1 : Continuous fun p : X × ℝ => Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p) :=
      ((by fun_prop : Continuous fun p : X × ℝ => Real.cos p.2).mul a0).add ((by fun_prop : Continuous fun p : X × ℝ => Real.sin p.2).mul a1)
    exact (ccm.mul c1.aestronglyMeasurable).sub (csm.mul a2.aestronglyMeasurable)
  have hcob : ∀ x ∈ PP, |co x| ≤ ((k:ℝ) + 1)^2 := by
    intro x hx
    have hx1 := PP_pos x hx
    change |eta k x.1 * Real.sin (ft F h x) / x.1^2| ≤ _
    by_cases hr : ((k:ℝ) + 1) * x.1 ≤ 1
    · rw [eta_zero hr]; simp; positivity
    · push_neg at hr
      rw [abs_div, abs_of_pos (by positivity : 0 < x.1^2), div_le_iff₀ (by positivity)]
      have h1 : |eta k x.1 * Real.sin (ft F h x)| ≤ 1 :=
        (mul4 (by rw [abs_of_nonneg (eta_bd k _).1]; exact (eta_bd k _).2)).trans (Real.abs_sin_le_one _)
      nlinarith
  have hcom : AEStronglyMeasurable co mm := ((((eta_cd k (n := 1)).continuous.comp continuous_fst).aestronglyMeasurable.mul
    (Real.continuous_sin.comp_aestronglyMeasurable hfm))).div₀ (by fun_prop : Continuous fun x : X => x.1^2).aestronglyMeasurable
  have hBrb : ∀ p : X × ℝ, p.1 ∈ PP → |Br p| ≤ (D 0 0 + D 0 1 + (D 1 0 + D 1 1)) + (M 0 + M 1) := by
    intro p hp
    have hx1 := PP_pos _ hp
    have s1 : |-Real.sin p.2| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one _
    have c1 := Real.abs_cos_le_one p.2
    refine (abs_sub _ _).trans (add_le_add ?_ (hal p))
    refine (mul4 (by rw [abs_of_pos hx1]; exact hp.1.2.le)).trans ?_
    refine (abs_add_le _ _).trans (add_le_add ((mul4 s1).trans ?_) ((mul4 c1).trans ?_))
    · exact (abs_add_le _ _).trans (add_le_add ((mul4 s1).trans (hD 0 0 _)) ((mul4 c1).trans (hD 0 1 _)))
    · exact (abs_add_le _ _).trans (add_le_add ((mul4 s1).trans (hD 1 0 _)) ((mul4 c1).trans (hD 1 1 _)))
  have i3 : Integrable T3 nn := by
    refine Integrable.of_bound ((hcom.comp_quasiMeasurePreserving q1).mul hBrc.aestronglyMeasurable)
      (((k:ℝ) + 1)^2 * ((D 0 0 + D 0 1 + (D 1 0 + D 1 1)) + (M 0 + M 1))) ?_
    filter_upwards [nnP] with p hp
    change |co p.1 * Br p| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hcob _ hp) (hBrb p hp) (abs_nonneg _) (by positivity)
  have z3 : ∫ p, T3 p ∂nn = 0 := by
    unfold nn at i3 ⊢
    rw [integral_prod _ i3]
    have : ∀ x, ∫ θ, T3 (x, θ) ∂th = 0 := fun x => by
      change ∫ θ, co x * Br (x, θ) ∂th = 0
      rw [integral_const_mul]
      have := circle_int (hg 0) (hg 1) x
      rw [show ∫ θ, Br (x, θ) ∂th = 0 from this, mul_zero]
    simp [this]
  -- the planar identity
  have iE : Integrable (fun p => T1 p + T2 p - T3 p) nn := (i1.add i2).sub i3
  have zE : ∫ p, (T1 p + T2 p - T3 p) ∂nn = 0 := by
    have hsl : ∀ᵐ θ ∂th, ∫ x, (T1 (x, θ) + T2 (x, θ) - T3 (x, θ)) ∂mm = 0 := by
      refine Eventually.of_forall fun θ => ?_
      let ga : Sp3 → ℝ := fun y => Real.cos θ * g 0 y + Real.sin θ * g 1 y
      have hga : ContDiff ℝ 1 ga := (contDiff_const.mul (hg 0)).add (contDiff_const.mul (hg 1))
      have hgas : tsupport ga ⊆ Metric.ball 0 1 := by
        refine (closure_minimal (fun y hy => ?_) ((isClosed_tsupport (g 0)).union (isClosed_tsupport (g 1)))).trans (union_subset (hsub 0) (hsub 1))
        by_contra hn
        rw [mem_union, not_or] at hn
        exact hy (by simp [ga, image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2])
      obtain ⟨kk, hkH, hk⟩ := test_mem hh hF hS hFm (Pol_tst k θ hga hgas) (Pol_tst k θ (hg 2) (hsub 2))
      refine Eq.trans ?_ (hweak kk hkH)
      refine integral_congr_ae ?_
      filter_upwards [hk, mm_ae] with x hx hxP
      have hx1 := PP_pos x hxP
      rw [hx, E_inner]
      obtain ⟨a1, a2⟩ := Pol_fd k θ hga x
      obtain ⟨b1, b2⟩ := Pol_fd k θ (hg 2) x
      have hgd : ∀ v, fderiv ℝ ga (Pol (x, θ)) v = Real.cos θ * fderiv ℝ (g 0) (Pol (x, θ)) v + Real.sin θ * fderiv ℝ (g 1) (Pol (x, θ)) v := by
        intro v
        have := (((hg 0).differentiable one_ne_zero (Pol (x, θ))).hasFDerivAt.const_mul (Real.cos θ)).fun_add
          (((hg 1).differentiable one_ne_zero (Pol (x, θ))).hasFDerivAt.const_mul (Real.sin θ))
        rw [this.fderiv]; rfl
      have hpr : pr (Pol (x, θ)) = x := pr_Pol (p := (x, θ)) hx1.le
      have hRR : RR (Pol (x, θ)) = x.1 := congrArg Prod.fst hpr
      have hcc : cc (Pol (x, θ)) = Real.cos θ := by
        unfold cc; rw [hRR]; change x.1 * Real.cos θ / x.1 = _; field_simp
      have hss : ss (Pol (x, θ)) = Real.sin θ := by
        unfold ss; rw [hRR]; change x.1 * Real.sin θ / x.1 = _; field_simp
      have alg := E_alg (c := Real.cos θ) (s := Real.sin θ) (Cf := Real.cos (ft F h x)) (Sf := Real.sin (ft F h x)) (r := x.1)
        (e := eta k x.1) (e' := deriv (eta k) x.1) (p := p0 F h x) (q := p1 F h x) (a := g 0 (Pol (x, θ))) (b := g 1 (Pol (x, θ)))
        (w20 := g 2 (Pol (x, θ)))
        (w00 := fderiv ℝ (g 0) (Pol (x, θ)) (ei 0)) (w10 := fderiv ℝ (g 0) (Pol (x, θ)) (ei 1))
        (w01 := fderiv ℝ (g 1) (Pol (x, θ)) (ei 0)) (w11 := fderiv ℝ (g 1) (Pol (x, θ)) (ei 1))
        (w02 := fderiv ℝ (g 2) (Pol (x, θ)) (ei 0)) (w12 := fderiv ℝ (g 2) (Pol (x, θ)) (ei 1))
        (w21 := fderiv ℝ (g 0) (Pol (x, θ)) (ei 2)) (w22 := fderiv ℝ (g 1) (Pol (x, θ)) (ei 2)) (w23 := fderiv ℝ (g 2) (Pol (x, θ)) (ei 2))
        (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
      have eT1 : T1 (x, θ) = eta k x.1 * ((p0 F h x * (Real.cos (ft F h x) * (Real.cos θ * (Real.cos θ * fderiv ℝ (g 0) (Pol (x, θ)) (ei 0) + Real.sin θ * fderiv ℝ (g 0) (Pol (x, θ)) (ei 1)) + Real.sin θ * (Real.cos θ * fderiv ℝ (g 1) (Pol (x, θ)) (ei 0) + Real.sin θ * fderiv ℝ (g 1) (Pol (x, θ)) (ei 1)))
            - Real.sin (ft F h x) * (Real.cos θ * fderiv ℝ (g 2) (Pol (x, θ)) (ei 0) + Real.sin θ * fderiv ℝ (g 2) (Pol (x, θ)) (ei 1)))
          + (Real.sin (ft F h x) / x.1) * (-Real.sin θ * (-Real.sin θ * fderiv ℝ (g 0) (Pol (x, θ)) (ei 0) + Real.cos θ * fderiv ℝ (g 0) (Pol (x, θ)) (ei 1)) + Real.cos θ * (-Real.sin θ * fderiv ℝ (g 1) (Pol (x, θ)) (ei 0) + Real.cos θ * fderiv ℝ (g 1) (Pol (x, θ)) (ei 1)))
          + p1 F h x * (Real.cos (ft F h x) * (Real.cos θ * fderiv ℝ (g 0) (Pol (x, θ)) (ei 2) + Real.sin θ * fderiv ℝ (g 1) (Pol (x, θ)) (ei 2)) - Real.sin (ft F h x) * fderiv ℝ (g 2) (Pol (x, θ)) (ei 2)))
          - (p0 F h x ^ 2 + p1 F h x ^ 2 + (Real.sin (ft F h x) / x.1)^2) * (Real.sin (ft F h x) * (Real.cos θ * g 0 (Pol (x, θ)) + Real.sin θ * g 1 (Pol (x, θ))) + Real.cos (ft F h x) * g 2 (Pol (x, θ)))) := by
        change eta k (RR (Pol (x, θ))) * Lam F h g (Pol (x, θ)) = _
        unfold Lam dUt Ut en
        rw [hpr, hRR]
        simp only [Fin.sum_univ_three]
        refine congrArg (fun z => eta k x.1 * z) ?_
        simp [dU, nu, tau, UU, hcc, hss, hRR]
        ring
      change T1 (x, θ) + p0 F h x * deriv (eta k) x.1 * (Real.cos (ft F h x) * (Real.cos θ * g 0 (Pol (x, θ)) + Real.sin θ * g 1 (Pol (x, θ))) - Real.sin (ft F h x) * g 2 (Pol (x, θ)))
        - eta k x.1 * Real.sin (ft F h x) / x.1^2 * (x.1 * (-Real.sin θ * (-Real.sin θ * fderiv ℝ (g 0) (Pol (x, θ)) (ei 0) + Real.cos θ * fderiv ℝ (g 0) (Pol (x, θ)) (ei 1))
          + Real.cos θ * (-Real.sin θ * fderiv ℝ (g 1) (Pol (x, θ)) (ei 0) + Real.cos θ * fderiv ℝ (g 1) (Pol (x, θ)) (ei 1)))
          - (Real.cos θ * g 0 (Pol (x, θ)) + Real.sin θ * g 1 (Pol (x, θ)))) =
        p0 F h x * (Real.cos (ft F h x) * fderiv ℝ (fun x : X => eta k x.1 * ga (Pol (x, θ))) x (1,0) - Real.sin (ft F h x) * fderiv ℝ (fun x : X => eta k x.1 * g 2 (Pol (x, θ))) x (1,0)
            - p0 F h x * (Real.sin (ft F h x) * (eta k x.1 * ga (Pol (x, θ))) + Real.cos (ft F h x) * (eta k x.1 * g 2 (Pol (x, θ)))))
        + p1 F h x * (Real.cos (ft F h x) * fderiv ℝ (fun x : X => eta k x.1 * ga (Pol (x, θ))) x (0,1) - Real.sin (ft F h x) * fderiv ℝ (fun x : X => eta k x.1 * g 2 (Pol (x, θ))) x (0,1)
            - p1 F h x * (Real.sin (ft F h x) * (eta k x.1 * ga (Pol (x, θ))) + Real.cos (ft F h x) * (eta k x.1 * g 2 (Pol (x, θ)))))
        + Real.sin (2 * ft F h x) / 2 / x.1 * ((Real.cos (ft F h x) * (eta k x.1 * ga (Pol (x, θ))) - Real.sin (ft F h x) * (eta k x.1 * g 2 (Pol (x, θ)))) / x.1)
      rw [a1, a2, b1, b2, hgd, hgd, hgd, Real.sin_two_mul, eT1]
      have hrr : x.1 / x.1^2 = 1 / x.1 := by field_simp
      have e3 : ∀ Z W : ℝ, eta k x.1 * Real.sin (ft F h x) / x.1^2 * (x.1 * Z - W) =
          eta k x.1 * (Real.sin (ft F h x) / x.1) * Z - eta k x.1 * Real.sin (ft F h x) / x.1^2 * W := by
        intro Z W; field_simp
      rw [e3]
      have ee : ∀ i, (EuclideanSpace.single i (1:ℝ) : Sp3) = ei i := fun _ => rfl
      simp only [ga, ee]
      linear_combination -alg
    unfold nn at iE ⊢
    rw [integral_prod_symm _ iE]
    rw [integral_congr_ae hsl]; simp
  have e1 : ∫ y in Cyl, eta k (RR y) * Lam F h g y = ∫ p, T1 p ∂nn := by
    rw [← Pol_mp.map_eq, integral_map Pol_mp.measurable.aemeasurable (by rw [Pol_mp.map_eq]; exact LIe.1)]
  have i12 : Integrable (fun p => T1 p + T2 p) nn := i1.add i2
  rw [integral_sub i12 i3, integral_add i1 i2, z3, sub_zero] at zE
  rw [e1]; linarith

theorem weakEq (hF : ContDiffOn ℝ 1 F PP) (hS : MemLp (Sp F) 2 mm) (hh : h ∈ H PP mm)
    (hs1 : MemLp (fun x => Real.sin (ft F h x) / x.1) 2 mm)
    (hweak : ∀ k ∈ H PP mm, ∫ x, inner ℝ (!₂[p0 F h x, p1 F h x, Real.sin (2 * ft F h x) / 2 / x.1] : E) (k x) ∂mm = 0)
    {g : Fin 3 → Sp3 → ℝ} (hg : ∀ j, ContDiff ℝ 1 (g j)) (hs : ∀ j, HasCompactSupport (g j))
    (hsub : ∀ j, tsupport (g j) ⊆ Metric.ball 0 1) :
    ∫ y in Cyl, Lam F h g y = 0 := by
  obtain ⟨L1, L2⟩ := Lam_int hF hS hs1 hg hs
  have LI : IntegrableOn (Lam F h g) Cyl := L1.sub L2
  have l1 := cut3 LI
  have hbd : ∀ j, ∃ M, 0 ≤ M ∧ ∀ y, ‖g j y‖ ≤ M := fun j => by
    obtain ⟨M, hM⟩ := (hs j).exists_bound_of_continuous (hg j).continuous
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  choose M hM0 hM using hbd
  have hP0 := hp0L (h := h) hS
  have l2 : Tendsto (fun k : ℕ => ∫ y in Cyl, eta k (RR y) * Lam F h g y) atTop (𝓝 0) := by
    have hz := ((cut_lim hP0).const_mul (th univ).toReal).const_mul (M 0 + M 1 + M 2)
    rw [mul_zero, mul_zero] at hz
    refine squeeze_zero_norm (fun k => ?_) hz
    rw [weak_k hF hS hh hs1 hweak hg hs hsub k, norm_neg]
    obtain ⟨C, hC0, hC⟩ := st_deriv_bd
    have hek : ∀ r, |deriv (eta k) r| ≤ (k + 1) * C := fun r => by
      rw [eta_deriv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < k + 1)]; exact mul_le_mul_of_nonneg_left (hC _).1 (by positivity)
    have hi : Integrable (fun x : X => |deriv (eta k) x.1 * p0 F h x|) mm :=
      ((hP0.integrable one_le_two).bdd_mul ((((eta_cd k (n := 1)).continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable)
        (Eventually.of_forall fun x => hek x.1)).norm
    have hi2 : Integrable (fun p : X × ℝ => |deriv (eta k) p.1.1 * p0 F h p.1|) nn := hi.comp_fst th
    have e : (th univ).toReal * ∫ x, |deriv (eta k) x.1 * p0 F h x| ∂mm = ∫ p : X × ℝ, |deriv (eta k) p.1.1 * p0 F h p.1| ∂nn := by
      unfold nn
      rw [integral_fun_fst (μ := mm) (ν := th) (fun x : X => |deriv (eta k) x.1 * p0 F h x|)]; rfl
    rw [e, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi2.const_mul _) (Eventually.of_forall fun p => ?_)
    have hal : |Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p)| ≤ M 0 + M 1 :=
      (abs_add_le _ _).trans (add_le_add ((mul4 (Real.abs_cos_le_one _)).trans (hM 0 _)) ((mul4 (Real.abs_sin_le_one _)).trans (hM 1 _)))
    have hg3 : |Real.cos (ft F h p.1) * (Real.cos p.2 * g 0 (Pol p) + Real.sin p.2 * g 1 (Pol p)) - Real.sin (ft F h p.1) * g 2 (Pol p)| ≤ M 0 + M 1 + M 2 :=
      (abs_sub _ _).trans (add_le_add ((mul4 (Real.abs_cos_le_one _)).trans hal) ((mul4 (Real.abs_sin_le_one _)).trans (hM 2 _)))
    rw [Real.norm_eq_abs, abs_mul, mul_comm (p0 F h p.1), mul_comm (M 0 + M 1 + M 2)]
    exact mul_le_mul_of_nonneg_left hg3 (abs_nonneg _)
  exact tendsto_nhds_unique l1 l2
end
end HM
end HMWsec

section HMYsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace HM
abbrev S3 := EuclideanSpace ℝ (Fin 3)
noncomputable def pj (y : S3) : S3 := ‖y‖⁻¹ • y

theorem pj_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) pj {0}ᶜ := by
  intro y hy
  exact (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).contDiffWithinAt
theorem pj_fd {w : S3} (hw : w ≠ 0) (v : S3) : HasFDerivAt pj
    (‖w‖⁻¹ • ContinuousLinearMap.id ℝ S3 + ((-(‖w‖^2)⁻¹) • (‖w‖⁻¹ • innerSL ℝ w)).smulRight w) w := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : HasFDerivAt (fun y : S3 => ‖y‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
    have h2 := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sqrt (by positivity)
    have e : (fun y : S3 => √(‖y‖^2)) = fun y => ‖y‖ := by ext y; exact Real.sqrt_sq (norm_nonneg _)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_fderiv ?_
    ext z; simp; field_simp
  have h3 := ((hasDerivAt_inv hn).comp_hasFDerivAt w h1).fun_smul (hasFDerivAt_id w)
  exact h3
theorem pj_fd_apply {w : S3} (hw : w ≠ 0) (v : S3) :
    fderiv ℝ pj w v = ‖w‖⁻¹ • v - ((‖w‖⁻¹)^3 * inner ℝ w v) • w := by
  rw [(pj_fd hw v).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]; congr 2; field_simp

/-- second derivative at a unit vector in a tangent direction -/
theorem pj_sff {y v : S3} (hy : ‖y‖ = 1) (hv : inner ℝ y v = 0) :
    fderiv ℝ (fun w => fderiv ℝ pj w v) y v = -(‖v‖^2) • y := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hev : (fun w => fderiv ℝ pj w v) =ᶠ[𝓝 y] fun w => ‖w‖⁻¹ • v - ((‖w‖⁻¹)^3 * inner ℝ w v) • w := by
    filter_upwards [isOpen_ne.mem_nhds hy0] with w hw using pj_fd_apply hw v
  rw [hev.fderiv_eq]
  have hn : ‖y‖ ≠ 0 := by rw [hy]; exact one_ne_zero
  have h1 : HasFDerivAt (fun y : S3 => ‖y‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h2 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by positivity)
    have e : (fun y : S3 => √(‖y‖^2)) = fun y => ‖y‖ := by ext y; exact Real.sqrt_sq (norm_nonneg _)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_fderiv ?_
    ext z; simp; field_simp
  have h2 := (hasDerivAt_inv hn).comp_hasFDerivAt y h1
  have h3 : HasFDerivAt (fun w : S3 => inner ℝ w v) (innerSL ℝ v) y := by
    have := (innerSL ℝ v).hasFDerivAt (x := y)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [real_inner_comm]
  have h4 : HasFDerivAt (fun w : S3 => ‖w‖⁻¹ • v - ((‖w‖⁻¹)^3 * inner ℝ w v) • w) _ y :=
    (h2.smul_const v).fun_sub (((h2.pow 3).fun_mul h3).fun_smul (hasFDerivAt_id y))
  rw [h4.fderiv]
  simp [hy, hv]

theorem pj_near {y z : S3} (hy : y ≠ 0) (hz : ‖z‖ = 1) : ‖y - pj y‖ ≤ ‖y - z‖ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : y - pj y = (1 - ‖y‖⁻¹) • y := by unfold pj; rw [sub_smul, one_smul]
  rw [h1, norm_smul, Real.norm_eq_abs]
  have h2 : |1 - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖z‖| := by
    rw [hz, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn]; congr 1; field_simp
  rw [h2]; exact abs_norm_sub_norm_le y z

theorem pj_rank {y : S3} (hy : ‖y‖ = 1) : Module.finrank ℝ (LinearMap.range (fderiv ℝ pj y).toLinearMap) = 2 := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hr : LinearMap.range (fderiv ℝ pj y).toLinearMap = (ℝ ∙ y)ᗮ := by
    ext w
    rw [LinearMap.mem_range, Submodule.mem_orthogonal_singleton_iff_inner_right]
    constructor
    · rintro ⟨v, rfl⟩
      change inner ℝ y (fderiv ℝ pj y v) = 0
      rw [pj_fd_apply hy0, hy, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hy]; simp
    · intro h
      refine ⟨w, ?_⟩
      change fderiv ℝ pj y w = w
      rw [pj_fd_apply hy0, hy, h]; simp
  rw [hr]
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y)
  rw [finrank_span_singleton hy0] at h1
  have h2 : Module.finrank ℝ S3 = 3 := by simp
  omega
end HM
end HMYsec

section HMXsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace HM
variable {m d L : ℝ}

theorem cos_near_one {f a : ℝ} (h : |f| ≤ a) : |Real.cos f - 1| ≤ a^2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := f)
  have h2 := Real.cos_le_one f
  have h3 : f^2 ≤ a^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg f]

theorem near_top (hm : 0 < m) (hL0 : 0 ≤ L) {κ : ℝ} (hκ : 0 < κ) (hd : 0 < d) {x : X} (hx : x ∈ PP) (hz : d + κ < x.2) {f : ℝ}
    (h1 : Fm m L d x ≤ f) (h2 : f ≤ Fp m d x) : |Real.cos f - 1| ≤ ((1 / κ + 4 * m) * x.1)^2 := by
  have hx1 := PP_pos x hx
  have f0 := Fm_nonneg (d := d) hm hL0 hx
  have h3 := (Fp_le (d := d) hm hx).2
  have h4 : SS d x ≤ 1 / κ * x.1 := by
    unfold SS
    have hpos : 0 < (x.2 - d) / x.1 := div_pos (by linarith) hx1
    have e1 : Real.arctan ((d - x.2) / x.1) = - Real.arctan ((x.2 - d) / x.1) := by
      rw [← Real.arctan_neg]; congr 1; ring
    have e2 := Real.arctan_inv_of_pos hpos
    have e3 : Real.arctan (((x.2 - d) / x.1)⁻¹) ≤ ((x.2 - d) / x.1)⁻¹ := atan_le (by positivity)
    have e4 : ((x.2 - d) / x.1)⁻¹ ≤ 1 / κ * x.1 := by
      rw [inv_div, div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hκ (by linarith)) hx1.le
    have e5 := Real.arctan_lt_pi_div_two ((x.2 + d) / x.1)
    linarith
  refine cos_near_one ?_
  rw [abs_of_nonneg (f0.trans h1)]; linarith

theorem near_mid (hm : 0 < m) (hL0 : 0 < L) {κ : ℝ} (hκ : 0 < κ) (hd : 0 < d) {x : X} (hx : x ∈ PP) (hz0 : 0 < x.2) (hz : x.2 < d - κ) {f : ℝ}
    (h1 : Fm m L d x ≤ f) (h2 : f ≤ Fp m d x) : |Real.cos f + 1| ≤ ((2 / (L * (κ * d)^3) + 4 * m) * x.1)^2 := by
  have hx1 := PP_pos x hx
  have h3 := (Fp_le (d := d) hm hx).2
  have h4 := SS_lt d x
  have hl : L * (κ * d)^3 ≤ l0 L d x.2 := by
    unfold l0 pz
    have : κ * d ≤ max (d^2 - x.2^2) 0 := le_max_of_le_left (by nlinarith)
    gcongr
  have hl0 : 0 < L * (κ * d)^3 := by positivity
  have hq : L * (κ * d)^3 / x.1 ≤ qq m L d x := by
    unfold qq
    have := div_le_div_of_nonneg_right hl hx1.le
    have : 0 ≤ m * x.1 + m * x.1^2 := by positivity
    linarith
  have hq0 : 0 < qq m L d x := lt_of_lt_of_le (by positivity) hq
  have h5 : Real.pi - Fm m L d x ≤ 2 / (L * (κ * d)^3) * x.1 := by
    have e1 := Real.arctan_inv_of_pos hq0
    have e2 : Real.arctan ((qq m L d x)⁻¹) ≤ (qq m L d x)⁻¹ := atan_le (by positivity)
    have e3 : (qq m L d x)⁻¹ ≤ x.1 / (L * (κ * d)^3) := by
      rw [← inv_div]; exact inv_anti₀ (by positivity) hq
    have e4 : 2 / (L * (κ * d)^3) * x.1 = 2 * (x.1 / (L * (κ * d)^3)) := by ring
    rw [e4]; unfold Fm; linarith
  have h6 : |Real.pi - f| ≤ (2 / (L * (κ * d)^3) + 4 * m) * x.1 := by
    have a1 : 0 ≤ 2 / (L * (κ * d)^3) * x.1 := by positivity
    have a2 : 0 ≤ 4 * m * x.1 := by positivity
    rw [abs_le]; constructor <;> linarith
  have h7 := cos_near_one h6
  rw [Real.cos_pi_sub] at h7
  rwa [show Real.cos f + 1 = -(-Real.cos f - 1) by ring, abs_neg]

/-- an a.e. bound between continuous functions on an open set holds everywhere -/
theorem ae_le_open {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsOpenPosMeasure]
    {W : Set Y} (hW : IsOpen W) {g ρ : Y → ℝ} (hg : ContinuousOn g W) (hρ : ContinuousOn ρ W)
    (h : ∀ᵐ y ∂(μ.restrict W), g y ≤ ρ y) : ∀ y ∈ W, g y ≤ ρ y := by
  have hO : IsOpen (W ∩ (fun y => g y - ρ y) ⁻¹' Ioi 0) := (hg.sub hρ).isOpen_inter_preimage hW isOpen_Ioi
  have hz : μ (W ∩ (fun y => g y - ρ y) ⁻¹' Ioi 0) = 0 := by
    rw [ae_restrict_iff' hW.measurableSet, ae_iff] at h
    refine measure_mono_null (fun y hy => ?_) h
    simp only [mem_setOf_eq, not_forall, not_le]
    exact ⟨hy.1, by have := hy.2; simp only [mem_preimage, mem_Ioi] at this; linarith⟩
  rw [hO.measure_eq_zero_iff μ] at hz
  intro y hy
  by_contra hn
  push_neg at hn
  have : y ∈ W ∩ (fun y => g y - ρ y) ⁻¹' Ioi 0 := ⟨hy, by simp only [mem_preimage, mem_Ioi]; linarith⟩
  rw [hz] at this; exact this
end HM
end HMXsec

section HMU1sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace HM

theorem ball_domain : OMA.S_mo_451013.IsBoundedSmoothDomain 3 (Metric.ball (0 : Sp3) 1) := by
  refine ⟨Metric.isOpen_ball, ⟨0, by simp⟩, Metric.isBounded_ball, fun x hx => ?_⟩
  refine ⟨univ, fun y => ‖y‖^2 - 1, isOpen_univ, mem_univ _, ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn, ?_, ?_, ?_⟩
  · ext y
    simp only [inter_univ, mem_ball_zero_iff, mem_setOf_eq, mem_univ, true_and]
    constructor
    · intro h; nlinarith [norm_nonneg y]
    · intro h; nlinarith [norm_nonneg y]
  · ext y
    rw [frontier_ball (0 : Sp3) one_ne_zero]
    simp only [inter_univ, mem_sphere_zero_iff_norm, mem_setOf_eq, mem_univ, true_and]
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg y]
  · intro y _ hy h0
    have h1 : HasFDerivAt (fun y : Sp3 => ‖y‖^2 - 1) (2 • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1
    rw [h1.fderiv] at h0
    have h2 := congrArg (fun L : Sp3 →L[ℝ] ℝ => L y) h0
    simp at h2
    rw [h2] at hy; simp at hy

theorem sphere_target : OMA.S_mo_451013.IsTargetSubmanifold 3 2 (Metric.sphere (0 : Sp3) 1) {0}ᶜ pj := by
  refine ⟨by norm_num, by norm_num, isCompact_sphere _ _, ⟨EuclideanSpace.single 0 1, by simp⟩, isOpen_compl_singleton, ?_, pj_cd, ?_, ?_, ?_, ?_⟩
  · rintro y hy rfl; simp at hy
  · intro y hy
    have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [mem_sphere_zero_iff_norm]; unfold pj; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
  · intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    unfold pj; rw [hy]; simp
  · intro y hy z hz
    exact pj_near hy (mem_sphere_zero_iff_norm.1 hz)
  · intro y hy
    exact pj_rank (mem_sphere_zero_iff_norm.1 hy)

theorem nsq (v : Sp3) : ‖v‖^2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
theorem inn (v w : Sp3) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

theorem UU_norm {f : ℝ} {y : Sp3} (h : cc y ^ 2 + ss y ^ 2 = 1) : ‖UU f y‖ = 1 := by
  have : ‖UU f y‖^2 = 1 := by
    rw [nsq]; simp [UU]
    linear_combination (Real.sin f)^2 * h + Real.sin_sq_add_cos_sq f
  nlinarith [norm_nonneg (UU f y)]

theorem UU_tan {f p q : ℝ} {y : Sp3} (h : cc y ^ 2 + ss y ^ 2 = 1) (i : Fin 3) : inner ℝ (UU f y) (dU f p q y i) = 0 := by
  rw [inn]
  fin_cases i <;> simp [UU, dU, nu, tau]
  · linear_combination (cc y * p * Real.sin f * Real.cos f) * h
  · linear_combination (ss y * p * Real.sin f * Real.cos f) * h
  · linear_combination (q * Real.sin f * Real.cos f) * h

theorem dU_en {f p q : ℝ} {y : Sp3} (h : cc y ^ 2 + ss y ^ 2 = 1) :
    ∑ i, ‖dU f p q y i‖^2 = p^2 + q^2 + (Real.sin f / RR y)^2 := by
  have hs := Real.sin_sq_add_cos_sq f
  obtain ⟨t, ht⟩ : ∃ t, Real.sin f / RR y = t := ⟨_, rfl⟩
  simp only [Fin.sum_univ_three, nsq]
  simp [dU, nu, tau, ht]
  have hc : Real.cos f ^ 2 = 1 - Real.sin f ^ 2 := by linarith
  have h' : ss y ^ 2 = 1 - cc y ^ 2 := by linarith
  ring_nf
  simp only [hc, h', show ss y ^ 4 = (ss y ^ 2)^2 by ring, show ss y ^ 3 = ss y ^ 2 * ss y by ring]
  ring

theorem axis_null : volume {y : Sp3 | RR y = 0} = 0 := by
  have h1 := Measure.addHaar_submodule (volume : Measure Sp3) (LinearMap.ker (EuclideanSpace.proj (0 : Fin 3) : Sp3 →L[ℝ] ℝ).toLinearMap) (by
    intro h
    have : (EuclideanSpace.single 0 1 : Sp3) ∈ LinearMap.ker (EuclideanSpace.proj (0 : Fin 3) : Sp3 →L[ℝ] ℝ).toLinearMap := by rw [h]; trivial
    rw [LinearMap.mem_ker] at this
    simp at this)
  refine measure_mono_null (fun y hy => ?_) h1
  have h2 := RR_sq y
  rw [mem_setOf_eq] at hy
  rw [hy] at h2
  have h3 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  exact h3

theorem cb : (Cyl ∩ Metric.ball 0 1 : Set Sp3) =ᵐ[volume] Metric.ball 0 1 := by
  have h : ∀ᵐ y : Sp3, RR y ≠ 0 := by rw [ae_iff]; simpa using axis_null
  filter_upwards [h] with y hy
  have : (y ∈ Cyl ∩ Metric.ball 0 1) = (y ∈ Metric.ball (0 : Sp3) 1) :=
    propext ⟨fun h => h.2, fun h => ⟨ball_cyl h (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)), h⟩⟩
  exact this
theorem ball_ae : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Sp3) 1)), y ∈ Cyl := by
  rw [← Measure.restrict_congr_set cb]
  exact (ae_restrict_mem (Cyl_open.inter Metric.isOpen_ball).measurableSet).mono fun y h => h.1
theorem ball_le : volume.restrict (Metric.ball (0 : Sp3) 1) ≤ volume.restrict Cyl := by
  rw [← Measure.restrict_congr_set cb]
  exact Measure.restrict_mono inter_subset_left le_rfl
theorem ball_int {G : Sp3 → ℝ} (hG : ∀ y, y ∉ Metric.ball (0 : Sp3) 1 → G y = 0) : ∫ y in Metric.ball 0 1, G y = ∫ y in Cyl, G y := by
  rw [← setIntegral_congr_set cb]
  exact (setIntegral_eq_of_subset_of_forall_diff_eq_zero Cyl_open.measurableSet inter_subset_left
    fun y hy => hG y fun h => hy.2 ⟨hy.1, h⟩).symm
end HM
end HMU1sec

section HMU2sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace HM
abbrev B1 : Set S3 := Metric.ball 0 1
abbrev Q1 : Set (ℝ × S3) := Ioo (0:ℝ) 1 ×ˢ B1

theorem Q1_meas : (volume.restrict Q1 : Measure (ℝ × S3)) = (volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict B1) := by
  rw [Measure.prod_restrict]; rfl
instance B1_fin : IsFiniteMeasure (volume.restrict B1 : Measure S3) := ⟨by simpa using measure_ball_lt_top⟩

theorem slice {ψ : ℝ × S3 → ℝ} (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Q1) (t : ℝ) :
    ContDiff ℝ 1 (fun x => ψ (t, x)) ∧ HasCompactSupport (fun x => ψ (t, x)) ∧ tsupport (fun x => ψ (t, x)) ⊆ B1 ∧
    ∀ x v, fderiv ℝ (fun x => ψ (t, x)) x v = fderiv ℝ ψ (t, x) (0, v) := by
  have hK : IsCompact (Prod.snd '' tsupport ψ) := hs.isCompact.image continuous_snd
  have hsu : Function.support (fun x => ψ (t, x)) ⊆ Prod.snd '' tsupport ψ := fun x hx => ⟨(t, x), subset_tsupport ψ hx, rfl⟩
  refine ⟨h.comp (contDiff_prodMk_right t), HasCompactSupport.of_support_subset_isCompact hK hsu,
    (closure_minimal hsu hK.isClosed).trans ?_, fun x v => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).2
  · have h1 := ((h.differentiable one_ne_zero (t, x)).hasFDerivAt).comp x (hasFDerivAt_prodMk_right t x)
    have h2 : fderiv ℝ (fun x => ψ (t, x)) x = _ := h1.fderiv
    rw [h2]; simp

theorem ig {G : S3 → ℝ} (hG : Integrable G (volume.restrict B1)) {χ : ℝ × S3 → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ) :
    Integrable (fun z => χ z * G z.2) (volume.restrict Q1) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hχ
  rw [Q1_meas]
  exact (hG.comp_snd _).bdd_mul hχ.aestronglyMeasurable (Eventually.of_forall hM)

theorem dv_cont {ψ : ℝ × S3 → ℝ} (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (v : ℝ × S3) :
    Continuous (fun z => fderiv ℝ ψ z v) ∧ HasCompactSupport (fun z => fderiv ℝ ψ z v) :=
  ⟨(h.continuous_fderiv one_ne_zero).clm_apply continuous_const, hs.fderiv_apply ℝ v⟩

theorem time_zero {G : S3 → ℝ} (hG : Integrable G (volume.restrict B1)) {ψ : ℝ × S3 → ℝ} (h : ContDiff ℝ 1 ψ)
    (hs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Q1) :
    ∫ z in Q1, fderiv ℝ ψ z (1, 0) * G z.2 = 0 := by
  have hi := ig hG (dv_cont h hs (1,0)).1 (dv_cont h hs (1,0)).2
  rw [Q1_meas] at hi ⊢
  rw [integral_prod_symm _ hi]
  have : ∀ x, ∫ t in Ioo (0:ℝ) 1, fderiv ℝ ψ (t, x) (1,0) * G x = 0 := by
    intro x
    rw [integral_mul_const]
    have e : ∫ t in Ioo (0:ℝ) 1, fderiv ℝ ψ (t, x) (1,0) = ∫ t, fderiv ℝ ψ (t, x) (1,0) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have : (t, x) ∉ tsupport ψ := fun hh => ht (hsub hh).1
      rw [image_eq_zero_of_notMem_tsupport (fun hh => this (tsupport_fderiv_subset ℝ hh))]; rfl
    have hc : HasCompactSupport (fun t => ψ (t, x)) :=
      HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_fst) fun t ht => ⟨(t, x), subset_tsupport ψ ht, rfl⟩
    have hd : ∀ t, HasDerivAt (fun t => ψ (t, x)) (fderiv ℝ ψ (t, x) (1,0)) t := fun t => by
      have h1 := ((h.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      exact h1
    have hcd : Continuous fun t : ℝ => fderiv ℝ ψ (t, x) (1,0) := (dv_cont h hs (1,0)).1.comp (by fun_prop)
    have hcs : HasCompactSupport fun t : ℝ => fderiv ℝ ψ (t, x) (1,0) := by
      have : (fun t : ℝ => fderiv ℝ ψ (t, x) (1,0)) = deriv (fun t => ψ (t, x)) := by ext t; exact (hd t).deriv.symm
      rw [this]; exact hc.deriv
    rw [e, integral_eq_zero_of_hasDerivAt_of_integrable hd (hcd.integrable_of_hasCompactSupport hcs)
      ((h.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, x))).integrable_of_hasCompactSupport hc), zero_mul]
  simp [this]

theorem space_id {G G' : S3 → ℝ} (hG : Integrable G (volume.restrict B1)) (hG' : Integrable G' (volume.restrict B1)) (i : Fin 3)
    (hW : ∀ ψ : S3 → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B1 →
      ∫ y in B1, ψ y * G' y = - ∫ y in B1, fderiv ℝ ψ y (EuclideanSpace.single i 1) * G y)
    {ψ : ℝ × S3 → ℝ} (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Q1) :
    ∫ z in Q1, ψ z * G' z.2 = - ∫ z in Q1, fderiv ℝ ψ z (0, EuclideanSpace.single i 1) * G z.2 := by
  have hi := ig hG (dv_cont h hs (0, EuclideanSpace.single i 1)).1 (dv_cont h hs (0, EuclideanSpace.single i 1)).2
  have hi' := ig hG' h.continuous hs
  rw [Q1_meas] at hi hi' ⊢
  rw [integral_prod _ hi, integral_prod _ hi', ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  obtain ⟨a, b, c, d⟩ := slice h hs hsub t
  have := hW _ a b c
  simp only [d] at this
  exact this

theorem comp_int {f : ℝ × S3 → S3} (hf : ∀ j, Integrable (fun z => f z j) (volume.restrict Q1)) (j : Fin 3) :
    (∫ z in Q1, f z) j = ∫ z in Q1, f z j :=
  ((EuclideanSpace.proj j : S3 →L[ℝ] ℝ).integral_comp_comm (Integrable.of_eval_piLp hf)).symm

theorem weak_of {U : S3 → S3} {D : S3 → Fin 3 → S3}
    (hN : ∀ᵐ y ∂(volume.restrict B1), ‖U y‖ = 1) (hUm : AEStronglyMeasurable U (volume.restrict B1))
    (hD : ∀ i, MemLp (fun y => D y i) 2 (volume.restrict B1))
    (hT : ∀ᵐ y ∂(volume.restrict B1), ∀ i, inner ℝ (U y) (D y i) = 0)
    (hW : ∀ ψ : S3 → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B1 → ∀ i j : Fin 3,
      ∫ y in B1, ψ y * D y i j = - ∫ y in B1, fderiv ℝ ψ y (EuclideanSpace.single i 1) * U y j)
    (hE : ∀ g : Fin 3 → S3 → ℝ, (∀ j, ContDiff ℝ 1 (g j)) → (∀ j, HasCompactSupport (g j)) → (∀ j, tsupport (g j) ⊆ B1) →
      ∫ y in B1, ((∑ i, ∑ j, D y i j * fderiv ℝ (g j) y (EuclideanSpace.single i 1)) - (∑ i, ‖D y i‖^2) * ∑ j, U y j * g j y) = 0) :
    OMA.S_mo_451013.IsWeakHMHF 3 3 B1 1 (Metric.sphere 0 1) pj (fun z => U z.2) (fun _ => 0) (fun z => D z.2) := by
  have aeQ : ∀ {p : S3 → Prop}, (∀ᵐ y ∂(volume.restrict B1), p y) → ∀ᵐ z ∂(volume.restrict Q1), p z.2 := by
    intro p hp; rw [Q1_meas]; exact Measure.quasiMeasurePreserving_snd.ae hp
  have hU : MemLp U 2 (volume.restrict B1) := MemLp.of_bound hUm 1 (hN.mono fun y h => h.le)
  have hUj : ∀ j, Integrable (fun y => U y j) (volume.restrict B1) := fun j => (hU.eval_piLp j).integrable one_le_two
  have hDj : ∀ i j, Integrable (fun y => D y i j) (volume.restrict B1) := fun i j => ((hD i).eval_piLp j).integrable one_le_two
  have hEn : Integrable (fun y => ∑ i, ‖D y i‖^2) (volume.restrict B1) := integrable_finset_sum _ fun i _ => (hD i).integrable_norm_pow two_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [aeQ hN] with z hz using mem_sphere_zero_iff_norm.2 hz
  · change MemLp _ 2 (volume.restrict Q1); rw [Q1_meas]; exact hU.comp_snd _
  · exact MemLp.zero
  · intro i; change MemLp _ 2 (volume.restrict Q1); rw [Q1_meas]; exact (hD i).comp_snd _
  · intro ψ h hs hsub
    have h1 : ContDiff ℝ 1 ψ := h.of_le (by exact_mod_cast le_top)
    have hi : ∀ j, Integrable (fun z => (OMA.S_mo_451013.dt ψ z • U z.2) j) (volume.restrict Q1) := fun j =>
      ig (hUj j) (dv_cont h1 hs (1,0)).1 (dv_cont h1 hs (1,0)).2
    simp only [smul_zero, integral_zero]
    rw [eq_comm, neg_eq_zero]
    ext j
    refine (comp_int hi j).trans ?_
    exact time_zero (hUj j) h1 hs hsub
  · intro i ψ h hs hsub
    have h1 : ContDiff ℝ 1 ψ := h.of_le (by exact_mod_cast le_top)
    have hi : ∀ j, Integrable (fun z => (OMA.S_mo_451013.dx i ψ z • U z.2) j) (volume.restrict Q1) := fun j =>
      ig (hUj j) (dv_cont h1 hs (0, EuclideanSpace.single i 1)).1 (dv_cont h1 hs (0, EuclideanSpace.single i 1)).2
    have hi' : ∀ j, Integrable (fun z => (ψ z • D z.2 i) j) (volume.restrict Q1) := fun j => ig (hDj i j) h1.continuous hs
    ext j
    refine (comp_int hi' j).trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg (comp_int hi j)).symm
    exact space_id (hUj j) (hDj i j) i (fun ψ a b c => hW ψ a b c i j) h1 hs hsub
  · intro φ h hs hsub
    have h1 : ContDiff ℝ 1 φ := h.of_le (by exact_mod_cast le_top)
    let g : Fin 3 → ℝ × S3 → ℝ := fun j z => φ z j
    have hg : ∀ j, ContDiff ℝ 1 (g j) := fun j => (EuclideanSpace.proj j : S3 →L[ℝ] ℝ).contDiff.comp h1
    have hgsu : ∀ j, Function.support (g j) ⊆ tsupport φ := fun j z hz => subset_tsupport φ fun h0 => hz (by simp [g, h0])
    have hgs : ∀ j, HasCompactSupport (g j) := fun j => HasCompactSupport.of_support_subset_isCompact hs.isCompact (hgsu j)
    have hgt : ∀ j, tsupport (g j) ⊆ Q1 := fun j => (closure_minimal (hgsu j) (isClosed_tsupport φ)).trans hsub
    have hgd : ∀ j z v, (fderiv ℝ φ z v) j = fderiv ℝ (g j) z v := fun j z v => by
      have := ((EuclideanSpace.proj j : S3 →L[ℝ] ℝ).hasFDerivAt (x := φ z)).comp z (h1.differentiable one_ne_zero z).hasFDerivAt
      have h2 : fderiv ℝ (g j) z = _ := this.fderiv
      rw [h2]; rfl
    let A : ℝ × S3 → ℝ := fun z => ∑ i, ∑ j, fderiv ℝ (g j) z (0, EuclideanSpace.single i 1) * D z.2 i j
    let B : ℝ × S3 → ℝ := fun z => ∑ j, g j z * ((∑ i, ‖D z.2 i‖^2) * U z.2 j)
    have iA : Integrable A (volume.restrict Q1) := integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      ig (hDj i j) (dv_cont (hg j) (hgs j) _).1 (dv_cont (hg j) (hgs j) _).2
    have hEU : ∀ j, Integrable (fun y => (∑ i, ‖D y i‖^2) * U y j) (volume.restrict B1) := fun j =>
      hEn.mul_bdd (c := 1) (hU.eval_piLp j).1 (hN.mono fun y hy => (PiLp.norm_apply_le (U y) j).trans hy.le)
    have iB : Integrable B (volume.restrict Q1) := integrable_finset_sum _ fun j _ => ig (hEU j) (hg j).continuous (hgs j)
    have eA : ∀ z : ℝ × S3, inner ℝ (0 : S3) (φ z) + ∑ i : Fin 3, inner ℝ (D z.2 i) (OMA.S_mo_451013.dx i φ z) = A z := by
      intro z
      rw [inner_zero_left, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hgd]; rfl
    have eB : ∀ᵐ z ∂(volume.restrict Q1), inner ℝ (- ∑ i : Fin 3, OMA.S_mo_451013.negSFF pj (U z.2) (D z.2 i)) (φ z) = B z := by
      filter_upwards [aeQ hN, aeQ hT] with z h3 h4
      have : (- ∑ i : Fin 3, OMA.S_mo_451013.negSFF pj (U z.2) (D z.2 i)) = (∑ i, ‖D z.2 i‖^2) • U z.2 := by
        rw [Finset.sum_smul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold OMA.S_mo_451013.negSFF
        rw [pj_sff h3 (h4 i), neg_smul, neg_neg]
      rw [this, PiLp.inner_apply]
      rfl
    refine (integral_congr_ae (Eventually.of_forall eA)).trans ?_
    refine Eq.trans ?_ (integral_congr_ae eB).symm
    rw [← sub_eq_zero, ← integral_sub iA iB]
    have iAB := iA.sub iB
    change Integrable (fun z => A z - B z) _ at iAB
    change ∫ z in Q1, (A z - B z) = 0
    rw [Q1_meas] at iAB ⊢
    rw [integral_prod _ iAB]
    have : ∀ t, ∫ x in B1, (A (t, x) - B (t, x)) = 0 := by
      intro t
      have hs := fun j => slice (hg j) (hgs j) (hgt j) t
      refine Eq.trans ?_ (hE (fun j x => g j (t, x)) (fun j => (hs j).1) (fun j => (hs j).2.1) (fun j => (hs j).2.2.1))
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [A, B, (hs _).2.2.2]
      rw [Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun j _ => by ring
    simp [this]
end HM
end HMU2sec

section HMU3sec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace HM

/-- the point on the axis at height `s` -/
noncomputable def ax (s : ℝ) : Sp3 := EuclideanSpace.single 2 s
theorem ax_cont : Continuous ax := by
  have : ax = fun s => s • (EuclideanSpace.single 2 1 : Sp3) := by ext s i; simp [ax]
  rw [this]; fun_prop
theorem ax_RR (s : ℝ) : RR (ax s) = 0 := by simp [RR, ax]
theorem ax_2 (s : ℝ) : ax s 2 = s := by simp [ax]
theorem ax_norm (s : ℝ) : ‖ax s‖ = |s| := by simp [ax]

theorem disc {m d L : ℝ} (hm : 0 < m) (hL0 : 0 < L) (hd : 0 < d) (hd4 : d ≤ 1/4) {f : X → ℝ}
    (hf : ∀ᵐ x ∂mm, Fm m L d x ≤ f x ∧ f x ≤ Fp m d x)
    {v : ℝ × Sp3 → Sp3} {W : Set (ℝ × Sp3)} (hWe : W = Ioo (3/4 : ℝ) 1 ×ˢ Metric.ball (0 : Sp3) (1/2))
    (hv : ContinuousOn v W) (hae : ∀ᵐ z ∂(volume.restrict W), v z 2 = Real.cos (f (pr z.2))) : False := by
  have hW : IsOpen W := by rw [hWe]; exact isOpen_Ioo.prod Metric.isOpen_ball
  have hv2 : ContinuousOn (fun z => v z 2) W := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn hv
  -- all a.e. facts, on W
  have hall : ∀ᵐ z ∂(volume.restrict W), z.2 ∈ Cyl ∧ Fm m L d (pr z.2) ≤ f (pr z.2) ∧ f (pr z.2) ≤ Fp m d (pr z.2) := by
    have h1 : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Sp3) 1)), y ∈ Cyl ∧ Fm m L d (pr y) ≤ f (pr y) ∧ f (pr y) ≤ Fp m d (pr y) :=
      ball_ae.and (ae_mono ball_le (pr_qmp.ae hf))
    have h2 : ∀ᵐ z ∂(volume.restrict Q1), z.2 ∈ Cyl ∧ Fm m L d (pr z.2) ≤ f (pr z.2) ∧ f (pr z.2) ≤ Fp m d (pr z.2) := by
      rw [Q1_meas]; exact Measure.quasiMeasurePreserving_snd.ae h1
    refine ae_mono (Measure.restrict_mono ?_ le_rfl) h2
    rw [hWe]
    exact prod_mono (Ioo_subset_Ioo (by norm_num) le_rfl) (Metric.ball_subset_ball (by norm_num))
  have hin : ∀ s : ℝ, |s| < 1/2 → ((7/8 : ℝ), ax s) ∈ W := fun s hs => by
    rw [hWe]; exact ⟨by norm_num, by rw [mem_ball_zero_iff, ax_norm]; exact hs⟩
  have cz : Continuous fun z : ℝ × Sp3 => z.2 2 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
  have gen : ∀ (V : Set (ℝ × Sp3)) (c C : ℝ), IsOpen V → (∀ z ∈ V, z.2 ∈ Cyl → Fm m L d (pr z.2) ≤ f (pr z.2) → f (pr z.2) ≤ Fp m d (pr z.2) →
      |Real.cos (f (pr z.2)) - c| ≤ (C * RR z.2)^2) → ∀ s, |s| < 1/2 → ((7/8 : ℝ), ax s) ∈ V → v (7/8, ax s) 2 = c := by
    intro V c C hV hb s hs hsV
    have := ae_le_open (μ := volume) (W := W ∩ V) (hW.inter hV) (g := fun z => |v z 2 - c|) (ρ := fun z => (C * RR z.2)^2)
      ((hv2.mono inter_subset_left).sub continuousOn_const).abs
      (((continuous_const.mul (RR_cont.comp continuous_snd)).pow 2).continuousOn) (by
        have hr : volume.restrict (W ∩ V) ≤ (volume.restrict W : Measure (ℝ × Sp3)) := Measure.restrict_mono inter_subset_left le_rfl
        filter_upwards [ae_mono hr hall, ae_mono hr hae, ae_restrict_mem (hW.inter hV).measurableSet] with z h1 h2 h3
        rw [h2]; exact hb z h3.2 h1.1 h1.2.1 h1.2.2) _ ⟨hin s hs, hsV⟩
    simp only [ax_RR, mul_zero] at this
    have h0 : |v (7/8, ax s) 2 - c| ≤ 0 := by simpa using this
    linarith [abs_nonpos_iff.1 h0]
  have top : ∀ s, d < s → s < 1/2 → v (7/8, ax s) 2 = 1 := by
    intro s h1 h2
    have hk : 0 < (s - d) / 2 := by linarith
    refine gen {z | d + (s - d) / 2 < z.2 2} 1 (1 / ((s - d) / 2) + 4 * m) (isOpen_lt continuous_const cz) (fun z hz hc h3 h4 => ?_) s
      (by rw [abs_of_pos (hd.trans h1)]; exact h2) (by simp only [mem_setOf_eq, ax_2]; linarith)
    exact near_top hm hL0.le hk hd hc hz h3 h4
  have mid : ∀ s, 0 < s → s < d → v (7/8, ax s) 2 = -1 := by
    intro s h1 h2
    have hk : 0 < (d - s) / 2 := by linarith
    refine gen ({z | 0 < z.2 2} ∩ {z | z.2 2 < d - (d - s) / 2}) (-1) (2 / (L * ((d - s) / 2 * d)^3) + 4 * m) ((isOpen_lt continuous_const cz).inter (isOpen_lt cz continuous_const))
      (fun z hz hc h3 h4 => ?_) s
      (by rw [abs_of_pos h1]; linarith) ⟨by simp only [mem_setOf_eq, ax_2]; exact h1, by simp only [mem_setOf_eq, ax_2]; linarith⟩
    rw [sub_neg_eq_add]
    exact near_mid hm hL0 hk hd hc hz.1 hz.2 h3 h4
  have hcd : ContinuousAt (fun s : ℝ => v (7/8, ax s) 2) d := by
    have h1 : ContinuousAt (fun z => v z 2) ((7/8 : ℝ), ax d) :=
      hv2.continuousAt (hW.mem_nhds (hin d (by rw [abs_of_pos hd]; linarith)))
    exact ContinuousAt.comp (f := fun s : ℝ => ((7/8 : ℝ), ax s)) h1 (continuous_const.prodMk ax_cont).continuousAt
  have l1 : v (7/8, ax d) 2 = 1 := by
    refine tendsto_nhds_unique (hcd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi d))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : d < 1/2)] with s hs using (top s hs.1 hs.2).symm
  have l2 : v (7/8, ax d) 2 = -1 := by
    refine tendsto_nhds_unique (hcd.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio d))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hd] with s hs using (mid s hs.1 hs.2).symm
  linarith
end HM
end HMU3sec

section HMZsec
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace HM

theorem exists_bad {ε : ℝ} (hε : 0 < ε) : ∃ (U : Sp3 → Sp3) (D : Sp3 → Fin 3 → Sp3),
    OMA.S_mo_451013.IsWeakHMHF 3 3 B1 1 (Metric.sphere 0 1) pj (fun z => U z.2) (fun _ => 0) (fun z => D z.2) ∧
    (∫ z in Q1, ∑ i : Fin 3, ‖D z.2 i‖^2) ≤ ε ∧
    ∀ v : ℝ × Sp3 → Sp3, ContinuousOn v (Ioo (3/4 : ℝ) 1 ×ˢ Metric.ball (0 : Sp3) (1/2)) →
      ¬ (∀ᵐ z ∂(volume.restrict (Ioo (3/4 : ℝ) 1 ×ˢ Metric.ball (0 : Sp3) (1/2))), v z = U z.2) := by
  have hε' : 0 < ε / ((th univ).toReal + 1) := by positivity
  obtain ⟨m, d, L, hm, hm1, hL, hd, hd4, h, hh, hbar, hS, hDD, hs1, hweak, hen⟩ := planar hε'
  have hL0 : 0 < L := by rw [hL]; positivity
  let F := Fp m d
  have hF : ContDiffOn ℝ 1 F PP := Fp_cd m d
  have hFm : AEStronglyMeasurable F mm := aem hF.continuousOn
  have hcs : ∀ᵐ y ∂(volume.restrict B1), cc y ^ 2 + ss y ^ 2 = 1 := ball_ae.mono fun y hy => cs_one (RR_pos hy)
  have een : ∀ᵐ y ∂(volume.restrict B1), ∑ i, ‖dUt F h y i‖^2 = en F h (pr y) := hcs.mono fun y hy => dU_en hy
  have hUm : AEStronglyMeasurable (Ut F h) (volume.restrict B1) :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_aestronglyMeasurable
      (aemeasurable_pi_lambda _ fun j => (Ut_meas (h := h) hFm j).aemeasurable).aestronglyMeasurable)).mono_measure ball_le
  have hD : ∀ i, MemLp (fun y => dUt F h y i) 2 (volume.restrict B1) := fun i =>
    (MemLp.of_eval_piLp (fun j => dUt_int hF hS hs1 i j)).mono_measure ball_le
  refine ⟨Ut F h, dUt F h, ?_, ?_, ?_⟩
  · refine weak_of (hcs.mono fun y hy => UU_norm hy) hUm hD (hcs.mono fun y hy i => UU_tan hy i) ?_ ?_
    · intro ψ hψ hs hsub i j
      have h1 := weakD_ball hF hS hh hs1 hψ hs hsub i j
      rw [ball_int, ball_int, h1]
      · intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hy (hsub (tsupport_fderiv_subset ℝ hh)))]; simp
      · intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hy (hsub hh)), zero_mul]
    · intro g hg hs hsub
      have h1 := weakEq hF hS hh hs1 hweak hg hs hsub
      rw [← ball_int] at h1
      · refine Eq.trans (integral_congr_ae ?_) h1
        filter_upwards [een] with y hy
        rw [hy]; rfl
      · intro y hy
        have a : ∀ j, g j y = 0 := fun j => image_eq_zero_of_notMem_tsupport (fun hh => hy (hsub j hh))
        have b : ∀ j, fderiv ℝ (g j) y = 0 := fun j => image_eq_zero_of_notMem_tsupport (fun hh => hy (hsub j (tsupport_fderiv_subset ℝ hh)))
        simp [Lam, a, b]
  · have ien := en_int (F := F) (h := h) hS hs1
    have ic := pr_int ien
    have iB : Integrable (fun y => ∑ i, ‖dUt F h y i‖^2) (volume.restrict B1) :=
      integrable_finsetSum _ fun i _ => (hD i).integrable_norm_pow two_ne_zero
    have e1 : ∫ z in Q1, ∑ i : Fin 3, ‖dUt F h z.2 i‖^2 = ∫ y in B1, ∑ i : Fin 3, ‖dUt F h y i‖^2 := by
      rw [Q1_meas, integral_fun_snd (μ := volume.restrict (Ioo (0:ℝ) 1)) (ν := volume.restrict B1) (fun y => ∑ i : Fin 3, ‖dUt F h y i‖^2)]
      simp [measureReal_def]
    have en0 : ∀ x, 0 ≤ en F h x := fun x => by unfold en; positivity
    have e2 : ∫ y in B1, en F h (pr y) ≤ ∫ y in Cyl, en F h (pr y) :=
      integral_mono_measure ball_le (Eventually.of_forall fun y => en0 _) ic
    have e3 : ∫ x, en F h x ∂mm ≤ ε / ((th univ).toReal + 1) := hen
    have t0 : 0 ≤ (th univ).toReal := ENNReal.toReal_nonneg
    rw [e1, integral_congr_ae een]
    refine e2.trans ?_
    rw [pr_integral ien.1]
    calc _ ≤ (th univ).toReal * (ε / ((th univ).toReal + 1)) := mul_le_mul_of_nonneg_left e3 t0
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  · intro v hv hae
    exact disc (f := ft F h) hm hL0 hd hd4 hbar rfl hv (hae.mono fun z hz => by rw [hz]; simp [Ut, UU])
end HM

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451013.main) := by
  intro H
  obtain ⟨ε, hε, H⟩ := H 3 3 2 (Metric.ball 0 1) (Metric.sphere 0 1) {0}ᶜ HM.pj (by norm_num) HM.ball_domain HM.sphere_target
  obtain ⟨U, D, hw, hE, hbad⟩ := HM.exists_bad hε
  have e1 : Set.Ioo ((1:ℝ) - 1 ^ 2) 1 = Set.Ioo 0 1 := by norm_num
  have e2 : Set.Ioo ((1:ℝ) - (1 / 2) ^ 2) 1 = Set.Ioo (3/4) 1 := by norm_num
  obtain ⟨v, hv, hae⟩ := H 1 (fun z => U z.2) (fun _ => 0) (fun z => D z.2) 1 0 1 one_pos one_pos (by rw [e1]) subset_rfl hw
    (by rw [e1, one_zpow, one_mul]; exact hE)
  rw [e2] at hv hae
  exact hbad v hv.continuousOn hae
end HMZsec
