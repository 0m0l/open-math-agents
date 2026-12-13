import OMAStatements.S_mo_171704
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace H171704

theorem test_bound {φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) :
    ∃ C, ∀ x, ‖φ x‖ ≤ C := h1.continuous.bounded_above_of_compact_support h2

theorem mul_test_integrable {v φ : ℝ → ℝ} {s : Set ℝ} (hv : IntegrableOn v s)
    (h1 : Continuous φ) (h2 : HasCompactSupport φ) :
    IntegrableOn (fun x => v x * φ x) s := by
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support h2
  exact hv.mul_bdd h1.aestronglyMeasurable (Eventually.of_forall hC)

theorem zero_off {φ : ℝ → ℝ} {s : Set ℝ} (h : tsupport φ ⊆ s) (x : ℝ) (hx : x ∉ s) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hx' => hx (h hx'))

theorem setInt_eq {g : ℝ → ℝ} {s : Set ℝ} (h : ∀ x, x ∉ s → g x = 0) :
    ∫ x in s, g x = ∫ x, g x := setIntegral_eq_integral_of_forall_compl_eq_zero h

/-- the bump with integral one in (a,b) -/
theorem exists_bump (a b : ℝ) (hab : a < b) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    tsupport ψ ⊆ Ioo a b ∧ ∫ x, ψ x = 1 ∧ ((a + b) / 2) ∈ tsupport ψ := by
  let B : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  refine ⟨B.normed volume, B.contDiff_normed, B.hasCompactSupport_normed, ?_, B.integral_normed, ?_⟩
  · rw [B.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    simp only [mem_Icc] at hx
    simp only [B] at hx
    constructor <;> linarith [hx.1, hx.2]
  · rw [B.tsupport_normed_eq]
    exact Metric.mem_closedBall_self (by simp only [B]; linarith)

theorem compact_in_Ioo {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ}
    (hsub : K ⊆ Ioo a b) : ∃ c d, a < c ∧ d < b ∧ K ⊆ Icc c d := by
  refine ⟨sInf K, sSup K, (hsub (hK.sInf_mem hne)).1, (hsub (hK.sSup_mem hne)).2, ?_⟩
  intro x hx
  exact ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩

theorem antideriv (a b : ℝ) (hab : a < b) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (c d : ℝ) (hac : a < c) (hdb : d < b) (hcd : c ≤ d) (hz : ∀ x, x ∉ Icc c d → χ x = 0)
    (hint : ∫ x, χ x = 0) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..x, χ t) ∧ HasCompactSupport (fun x => ∫ t in a..x, χ t) ∧
      tsupport (fun x => ∫ t in a..x, χ t) ⊆ Ioo a b ∧
      deriv (fun x => ∫ t in a..x, χ t) = χ := by
  have hc : Continuous χ := hχ.continuous
  have hder : ∀ x, HasDerivAt (fun x => ∫ t in a..x, χ t) (χ x) x :=
    fun x => (hc.integral_hasStrictDerivAt a x).hasDerivAt
  have hderiv : deriv (fun x => ∫ t in a..x, χ t) = χ := funext fun x => (hder x).deriv
  have hsupp : ∀ x, x ∉ Icc ((a + c) / 2) ((d + b) / 2) → ∫ t in a..x, χ t = 0 := by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        apply hz
        simp only [mem_Icc, not_and_or, not_le]
        left
        rcases le_total a x with h | h
        · rw [uIcc_of_le h] at ht; linarith [ht.2]
        · rw [uIcc_of_ge h] at ht; linarith [ht.2]
    · rw [intervalIntegral.integral_eq_integral_of_support_subset, hint]
      intro t ht
      have : t ∈ Icc c d := by
        by_contra h'
        exact ht (hz t h')
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsub : Function.support (fun x => ∫ t in a..x, χ t) ⊆ Icc ((a + c) / 2) ((d + b) / 2) := by
    intro x hx
    by_contra h'
    exact hx (hsupp x h')
  refine ⟨?_, ?_, ?_, hderiv⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hder x).differentiableAt, by rw [hderiv]; exact hχ⟩
  · exact HasCompactSupport.intro isCompact_Icc hsupp
  · intro x hx
    have := closure_minimal hsub isClosed_Icc hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem dbr (a b : ℝ) (hab : a < b) (v : ℝ → ℝ) (hv : IntegrableOn v (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      ∫ t in Ioo a b, v t * deriv ψ t = 0) :
    ∃ C : ℝ, ∀ᵐ x, x ∈ Ioo a b → v x = C := by
  obtain ⟨ψ0, h0s, h0c, h0t, h0i, h0m⟩ := exists_bump a b hab
  set C := ∫ t in Ioo a b, v t * ψ0 t with hC
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t in Ioo a b, v t * φ t = (∫ x, φ x) * C := by
    intro φ hs hc ht
    set I := ∫ y, φ y with hI
    set χ : ℝ → ℝ := fun x => φ x - I * ψ0 x with hχ
    have hχs : ContDiff ℝ ∞ χ := hs.sub (contDiff_const.mul h0s)
    have hK : IsCompact (tsupport φ ∪ tsupport ψ0) := IsCompact.union hc h0c
    obtain ⟨c, d, hac, hdb, hKsub⟩ :=
      compact_in_Ioo hK ⟨_, Or.inr h0m⟩ (union_subset ht h0t)
    have hcd : c ≤ d := by
      have := hKsub (Or.inr h0m); exact this.1.trans this.2
    have hz : ∀ x, x ∉ Icc c d → χ x = 0 := by
      intro x hx
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx (hKsub (Or.inl h')))
      have h2 : ψ0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx (hKsub (Or.inr h')))
      simp [hχ, h1, h2]
    have hφi : Integrable φ := hs.continuous.integrable_of_hasCompactSupport hc
    have hψi : Integrable ψ0 := h0s.continuous.integrable_of_hasCompactSupport h0c
    have hint : ∫ x, χ x = 0 := by
      simp only [hχ]
      rw [integral_sub hφi (hψi.const_mul _), integral_const_mul, h0i]; ring
    obtain ⟨e1, e2, e3, e4⟩ := antideriv a b hab χ hχs c d hac hdb hcd hz hint
    have h5 := h _ e1 e2 e3
    rw [e4] at h5
    have i1 : IntegrableOn (fun t => v t * φ t) (Ioo a b) := mul_test_integrable hv hs.continuous hc
    have i2 : IntegrableOn (fun t => v t * ψ0 t) (Ioo a b) :=
      mul_test_integrable hv h0s.continuous h0c
    have e5 : (fun t => v t * χ t) = fun t => v t * φ t - I * (v t * ψ0 t) := by
      funext t; simp only [hχ]; ring
    rw [e5, integral_sub i1 (i2.const_mul I), integral_const_mul] at h5
    linarith
  refine ⟨C, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => v x - C) (Ioo a b) :=
    (hv.sub (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).locallyIntegrableOn
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [hae] with x hx hxI
    have := hx hxI; linarith
  · intro g hs hc ht
    have hgi : Integrable g := hs.continuous.integrable_of_hasCompactSupport hc
    rw [← setInt_eq (s := Ioo a b) (fun x hx => by rw [zero_off ht x hx]; simp)]
    have e6 : (fun x => g x • (v x - C)) = fun x => v x * g x - C * g x := by
      funext x; simp only [smul_eq_mul]; ring
    rw [e6, integral_sub (mul_test_integrable hv hs.continuous hc) (hgi.integrableOn.const_mul C),
      integral_const_mul, key g hs hc ht,
      setInt_eq (s := Ioo a b) (fun x hx => zero_off ht x hx)]
    ring

theorem lip_comp_ac {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g) {W : ℝ → ℝ} {a b : ℝ}
    (hW : AbsolutelyContinuousOnInterval W a b) :
    AbsolutelyContinuousOnInterval (fun x => g (W x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hW ⊢
  intro ε hε
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := hW (ε / ((K : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hsum => ?_⟩
  have h1 := h E hE hsum
  calc ∑ i ∈ Finset.range E.1, dist (g (W (E.2 i).1)) (g (W (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, (K : ℝ) * dist (W (E.2 i).1) (W (E.2 i).2) :=
        Finset.sum_le_sum (fun i _ => hg.dist_le_mul _ _)
    _ = (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (W (E.2 i).1) (W (E.2 i).2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left h1.le (by positivity)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hK]
        nlinarith

theorem ac_of_test {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval φ a b := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  exact (hs.of_le (by exact_mod_cast le_top)).contDiffOn

theorem ibp_test (a b : ℝ) (hab : a < b) {W : ℝ → ℝ} (hW : AbsolutelyContinuousOnInterval W a b)
    {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ Ioo a b) :
    ∫ t in Ioo a b, W t * deriv φ t = - ∫ t in Ioo a b, deriv W t * φ t := by
  have h := hW.integral_mul_deriv_eq_deriv_mul (ac_of_test hs a b)
  rw [zero_off ht a (fun h => lt_irrefl a h.1), zero_off ht b (fun h => lt_irrefl b h.2),
    intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  rw [h]; ring

end H171704

open H171704 in
theorem OMA.solution : type_of% @OMA.S_mo_171704.main := by
  intro a b hab f hf hM u u' hu hu' hdist φ hs hc ht
  obtain ⟨M, hM⟩ := hM
  set W : ℝ → ℝ := fun x => ∫ t in a..x, u' t with hWdef
  have hu'i : IntervalIntegrable u' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hu'
  have hWac : AbsolutelyContinuousOnInterval W a b :=
    hu'i.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hWder : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt W (u' x) x := by
    filter_upwards [hu'i.ae_hasDerivAt_integral] with x hx hxI
    exact hx hxI a left_mem_uIcc
  have hIoo : Ioo a b ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self
  have dW : ∀ᵐ x, x ∈ Ioo a b → deriv W x = u' x := by
    filter_upwards [hWder] with x hx hxI
    exact (hx (hIoo hxI)).deriv
  have hWint : IntegrableOn W (Ioo a b) := by
    have : ContinuousOn W (Icc a b) := by
      have := hWac.continuousOn; rwa [uIcc_of_le hab.le] at this
    exact (this.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have step : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      ∫ t in Ioo a b, (u t - W t) * deriv ψ t = 0 := by
    intro ψ hψs hψc hψt
    have hdc : Continuous (deriv ψ) := hψs.continuous_deriv (by exact_mod_cast le_top)
    have hdsupp : HasCompactSupport (deriv ψ) := hψc.deriv
    have e1 : (fun t => (u t - W t) * deriv ψ t) = fun t => u t * deriv ψ t - W t * deriv ψ t := by
      funext t; ring
    rw [e1, integral_sub (mul_test_integrable hu hdc hdsupp) (mul_test_integrable hWint hdc hdsupp),
      hdist ψ hψs hψc hψt, ibp_test a b hab hWac hψs hψt]
    have e2 : ∫ t in Ioo a b, deriv W t * ψ t = ∫ t in Ioo a b, u' t * ψ t := by
      apply setIntegral_congr_ae measurableSet_Ioo
      filter_upwards [dW] with x hx hxI
      rw [hx hxI]
    rw [e2]; ring
  obtain ⟨C, hC⟩ := dbr a b hab (fun t => u t - W t) (hu.sub hWint) step
  have hfl : LipschitzWith (Real.toNNReal M) f := by
    apply lipschitzWith_of_nnnorm_deriv_le hf
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact le_max_of_le_left (by simpa [Real.norm_eq_abs] using hM x)
  have hgl : LipschitzWith (Real.toNNReal M) (fun y => f (y + C)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have := hfl.dist_le_mul (x + C) (y + C)
    simpa [dist_add_right] using this
  set V : ℝ → ℝ := fun x => f (W x + C) with hVdef
  have hVac : AbsolutelyContinuousOnInterval V a b := lip_comp_ac hgl hWac
  have hVder : ∀ᵐ x, x ∈ Ioo a b → deriv V x = deriv f (u x) * u' x := by
    filter_upwards [hWder, hC] with x hx1 hx2 hxI
    have h1 : HasDerivAt (fun x => W x + C) (u' x) x := (hx1 (hIoo hxI)).add_const C
    have h2 := (hf (W x + C)).hasDerivAt.comp x h1
    have h3 : W x + C = u x := by have := hx2 hxI; linarith
    have h2' : HasDerivAt V (deriv f (W x + C) * u' x) x := h2
    rw [h2'.deriv, h3]
  have hfu : ∀ᵐ x, x ∈ Ioo a b → f (u x) = V x := by
    filter_upwards [hC] with x hx hxI
    have := hx hxI
    show f (u x) = f (W x + C)
    congr 1; linarith
  have e3 : ∫ t in Ioo a b, f (u t) * deriv φ t = ∫ t in Ioo a b, V t * deriv φ t := by
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [hfu] with x hx hxI
    rw [hx hxI]
  have e4 : ∫ t in Ioo a b, deriv V t * φ t = ∫ t in Ioo a b, (deriv f (u t) * u' t) * φ t := by
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [hVder] with x hx hxI
    rw [hx hxI]
  rw [e3, ibp_test a b hab hVac hs ht, e4]
