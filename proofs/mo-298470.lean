import OMAStatements.S_mo_298470
open MeasureTheory FourierTransform Set ComplexConjugate
open scoped SchwartzMap ContDiff Convolution
noncomputable section

/- We work with integrable, square-integrable frequency data. First identify
the integral inverse transform with the Plancherel inverse by testing against
Schwartz functions. This allows both pointwise and Hilbert space arguments. -/
abbrev TwoSpace := Lp ℂ 2 (volume : Measure ℝ)

set_option maxHeartbeats 1200000 in
lemma continuous_inv (f : ℝ → ℂ) (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  exact VectorFourier.fourierIntegral_continuous (L := -innerₗ ℝ)
    Real.continuous_fourierChar (by exact (innerSL ℝ (E := ℝ)).continuous₂.neg) hf

set_option maxHeartbeats 1200000 in
lemma inv_ae (f : ℝ → ℂ) (hf : Integrable f) (hf2 : MemLp f 2) :
    ⇑(𝓕⁻ (hf2.toLp f) : TwoSpace) =ᵐ[volume] 𝓕⁻ f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_inv f hf).locallyIntegrable
  intro g hg hcg
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hcg.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hc.toSchwartzMap hd
  have hfli : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    simp [mul_comm]
  have e := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
    Real.continuous_fourierChar (by exact (innerSL ℝ (E := ℝ)).continuous₂.neg)
    (G.integrable (μ := volume)) hf
  rw [hfli] at e
  change (∫ x, 𝓕⁻ (⇑G) x • f x) = ∫ x, G x • 𝓕⁻ f x at e
  have d := DFunLike.congr_fun (Lp.fourierInv_toTemperedDistribution_eq (hf2.toLp f)) G
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, SchwartzMap.fourierInv_coe] at d
  have eq : (∫ x, G x • (𝓕⁻ (hf2.toLp f) : TwoSpace) x) = ∫ x, G x • 𝓕⁻ f x := by
    rw [← d, ← e]
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx]
  simpa [G, Complex.coe_smul] using eq

set_option maxHeartbeats 1200000 in
lemma inv_two (f : ℝ → ℂ) (hf : Integrable f) (hf2 : MemLp f 2) : MemLp (𝓕⁻ f) 2 :=
  (Lp.memLp _).ae_eq (inv_ae f hf hf2)

set_option maxHeartbeats 1200000 in
lemma inv_inner {f g : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2)
    (hg : Integrable g) (hg2 : MemLp g 2) :
    (∫ x, 𝓕⁻ f x * conj (𝓕⁻ g x)) = ∫ x, f x * conj (g x) := by
  have e := Lp.inner_fourier_eq (𝓕⁻ (hg2.toLp g) : TwoSpace) (𝓕⁻ (hf2.toLp f) : TwoSpace)
  rw [fourier_fourierInv_eq, fourier_fourierInv_eq, L2.inner_def, L2.inner_def] at e
  refine Eq.trans ?_ (e.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [inv_ae f hf hf2, inv_ae g hg hg2] with x hx hy
    simp only [RCLike.inner_apply, hx, hy, starRingEnd_apply]
  · apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply, hx, hy, starRingEnd_apply]

set_option maxHeartbeats 1200000 in
lemma inv_norm (f : ℝ → ℂ) (hf : Integrable f) (hf2 : MemLp f 2) :
    (∫ x, ‖𝓕⁻ f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal]
    using inv_inner hf hf2 hf hf2
open scoped SchwartzMap Topology
open Filter
local instance fourFact : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

namespace FourExt
abbrev X (p : ENNReal) := Lp ℂ p (volume : Measure ℝ)

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

def times {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p 4 q]
    (w : X p) : X 4 →L[ℂ] X q :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume p 4 q w

set_option maxHeartbeats 1200000 in
lemma times_ae {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p 4 q]
    (w : X p) (u : X 4) :
    ⇑(times (q := q) w u) =ᵐ[volume] fun x => w x * u x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := q) w u

set_option maxHeartbeats 1200000 in
lemma by_density (A : X 2 →L[ℂ] X 2) (B : X 4 →L[ℂ] X 4)
    (C : X 4 →L[ℂ] X 2) (D : X 4 →L[ℂ] X 4)
    (h : ∀ s : 𝓢(ℝ, ℂ), ⇑(A (C (s.toLp 4))) =ᵐ[volume] ⇑(B (D (s.toLp 4))))
    (u : X 4) : ⇑(A (C u)) =ᵐ[volume] ⇑(B (D u)) := by
  have hd : DenseRange (fun s : 𝓢(ℝ, ℂ) => s.toLp 4) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hd u)
  refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp
    (A.continuous.continuousAt.tendsto.comp (C.continuous.continuousAt.tendsto.comp ht))) ?_
  refine TendstoInMeasure.congr ?_ EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp
    (B.continuous.continuousAt.tendsto.comp (D.continuous.continuousAt.tendsto.comp ht)))
  intro n
  obtain ⟨s, hs⟩ := hv n
  change ⇑(B (D (v n))) =ᵐ[volume] ⇑(A (C (v n)))
  rw [← hs]
  exact (h s).symm

/- Factor through multiplication by a bounded L⁴ function. -/
set_option maxHeartbeats 1200000 in
lemma factor (f : X 2) (g : X 4) (h : ⇑f =ᵐ[volume] ⇑g) :
    ∃ (w : ℝ → ℂ) (_ : MemLp w 4) (_ : MemLp w ⊤) (u : X 4),
      ⇑g =ᵐ[volume] fun x => w x * u x := by
  let r := fun x => Real.sqrt ‖g x‖
  have hr : MemLp r 4 := by
    have h2 := (Lp.memLp f).ae_eq h
    have he : (2 : ENNReal) / (1 / 2) = 4 := by
      rw [one_div, div_eq_mul_inv, inv_inv]
      norm_num
    have hh := h2.norm_rpow_div (1/2)
    rw [he] at hh
    simpa [r, Real.sqrt_eq_rpow] using hh
  have hr0 (x : ℝ) : 0 ≤ r x := Real.sqrt_nonneg _
  have hrr (x : ℝ) : r x ^ 2 = ‖g x‖ := Real.sq_sqrt (norm_nonneg _)
  let w := fun x => ((r x / (1+r x) : ℝ) : ℂ)
  have hw : AEStronglyMeasurable w volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hr.1.div₀ ((aestronglyMeasurable_const (b := (1:ℝ))).add hr.1))
  have hw' (x : ℝ) : ‖w x‖ = r x / (1+r x) := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hr0 x) (add_nonneg zero_le_one (hr0 x)))]
  have hw4 : MemLp w 4 := hr.mono' hw <| ae_of_all _ fun x => by
    rw [hw']
    exact div_le_self (hr0 x) (le_add_of_nonneg_right (hr0 x))
  have hwt : MemLp w ⊤ := memLp_top_of_bound hw 1 <| ae_of_all _ fun x => by
    rw [hw', div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hr0 x))]
    simp
  let v := fun x => g x / (r x : ℂ)
  have hv : MemLp v 4 := by
    refine hr.mono' ((Lp.memLp g).1.div₀
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hr.1)) (ae_of_all _ fun x => ?_)
    change ‖g x / (r x : ℂ)‖ ≤ r x
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr0 x), ← hrr x]
    by_cases hz : r x = 0
    · simp [hz]
    rw [sq, mul_div_cancel_right₀ _ hz]
  refine ⟨w, hw4, hwt, ((Lp.memLp g).add hv).toLp _, ((Lp.memLp g).add hv).coeFn_toLp.mono ?_⟩
  intro x hx
  change g x = w x * (((Lp.memLp g).add hv).toLp _ x)
  rw [hx]
  change g x = ((r x / (1+r x) : ℝ) : ℂ) * (g x + g x / (r x : ℂ))
  by_cases hz : g x = 0
  · simp [hz]
  have hrx : 0 < r x := Real.sqrt_pos.2 (norm_pos_iff.mpr hz)
  have ha : (r x : ℂ) ≠ 0 := by exact_mod_cast hrx.ne'
  have hb : (1 : ℂ) + r x ≠ 0 := by exact_mod_cast (add_pos zero_lt_one hrx).ne'
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma transfer (A : X 2 →L[ℂ] X 2) (B : X 4 →L[ℂ] X 4)
    (h : ∀ s : 𝓢(ℝ, ℂ), ⇑(A (s.toLp 2)) =ᵐ[volume] ⇑(B (s.toLp 4)))
    (f : X 2) (g : X 4) (hfg : ⇑f =ᵐ[volume] ⇑g) :
    ⇑(A f) =ᵐ[volume] ⇑(B g) := by
  have first (s : 𝓢(ℝ, ℂ)) (u : X 4) :
      ⇑(A (times (q := 2) (s.toLp 4) u)) =ᵐ[volume] ⇑(B (times (q := 4) (s.toLp ⊤) u)) := by
    have step := by_density A B (times (q := 2) (s.toLp 4)) (times (q := 4) (s.toLp ⊤))
    exact step (fun t => by
      let z := SchwartzMap.smulLeftCLM ℂ (⇑s) t
      have aux (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p 4 q] :
          times (q := q) (s.toLp p) (t.toLp 4) = z.toLp q := by
        apply Lp.ext
        filter_upwards [times_ae (q := q) (s.toLp p) (t.toLp 4), s.coeFn_toLp p,
          t.coeFn_toLp 4, z.coeFn_toLp q] with x hx h1 h2 h3
        rw [hx, h1, h2, h3]
        exact (SchwartzMap.smulLeftCLM_apply_apply s.hasTemperateGrowth t x).symm
      rw [aux 4 2, aux ⊤ 4]
      exact h z) u
  obtain ⟨w, hw, hw', u, hu⟩ := factor f g hfg
  have e : times (q := 2) (hw.toLp w) u = f := by
    apply Lp.ext
    filter_upwards [times_ae (q := 2) (hw.toLp w) u, hw.coeFn_toLp, hu, hfg] with x ha hb hc hd
    rw [ha, hb, hd, hc]
  have e' : times (q := 4) (hw'.toLp w) u = g := by
    apply Lp.ext
    filter_upwards [times_ae (q := 4) (hw'.toLp w) u, hw'.coeFn_toLp, hu] with x ha hb hc
    rw [ha, hb, hc]
  rw [← e, ← e']
  have step := by_density A B (times (q := 2) (hw.toLp w)) (times (q := 4) (hw'.toLp w))
  exact step (fun t => by
    have aux (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p 4 q]
        (hwp : MemLp w p) :
        times (q := q) (hwp.toLp w) (t.toLp 4) = times (q := q) (t.toLp p) (hw.toLp w) := by
      apply Lp.ext
      filter_upwards [times_ae (q := q) (hwp.toLp w) (t.toLp 4),
        times_ae (q := q) (t.toLp p) (hw.toLp w), t.coeFn_toLp p, t.coeFn_toLp 4,
        hwp.coeFn_toLp, hw.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, h3, h4, h5, h6, mul_comm]
    rw [aux 4 2 hw, aux ⊤ 4 hw']
    exact first t (hw.toLp w)) u

end FourExt

open FourExt

set_option maxHeartbeats 1200000 in
private lemma norm_fourth (u : X 4) (f : ℝ → ℂ) (hu : ⇑u =ᵐ[volume] f) :
    ‖u‖ ^ 4 = ∫ x, ‖f x‖ ^ 4 := by
  have hf := (Lp.memLp u).ae_eq hu
  rw [Lp.norm_def, eLpNorm_congr_ae hu, hf.eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num)]
  have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4]
  simp only [Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_inv_natCast_pow (by positivity)
    (by norm_num)]

set_option maxHeartbeats 1200000 in
lemma extend_four (M : Set ℝ) (hm : MeasurableSet M)
    (h : ∀ f : ℝ → ℂ, Integrable f → MemLp f 2 → MemLp (𝓕⁻ f) 4 →
      MemLp (𝓕⁻ (M.indicator f)) 4 ∧
      (∫ x, ‖𝓕⁻ (M.indicator f) x‖ ^ 4) ≤ 4096 * ∫ x, ‖𝓕⁻ f x‖ ^ 4) :
    OMA.S_mo_298470.IsIndicatorMultiplier M 4 := by
  let w := M.indicator (fun _ : ℝ => (1 : ℂ))
  have hw : MemLp w ⊤ volume := (memLp_top_const (1 : ℂ)).indicator hm
  let P : X 2 →L[ℂ] X 2 :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (hw.toLp w)
  have hP (u : X 2) : ⇑(P u) =ᵐ[volume] M.indicator (⇑u) := by
    have hp : ⇑(P u) =ᵐ[volume] fun x => hw.toLp w x * u x :=
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hw.toLp w) u
    filter_upwards [hp, hw.coeFn_toLp] with x hx hy
    rw [hx, hy]
    by_cases hh : x ∈ M <;> simp [w, hh]
  let A := (fourierInvCLM ℂ (X 2)).comp (P.comp (fourierCLM ℂ (X 2)))
  let D : 𝓢(ℝ, ℂ) →L[ℂ] X 2 := A.comp (SchwartzMap.toLpCLM ℂ ℂ 2 volume)
  have hd (s : 𝓢(ℝ, ℂ)) : MemLp (⇑(D s)) 4 ∧
      (∫ x, ‖D s x‖ ^ 4) ≤ 4096 * ∫ x, ‖s x‖ ^ 4 := by
    have hi : 𝓕⁻ (⇑(𝓕 s : 𝓢(ℝ, ℂ))) = ⇑s := by
      rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
    have hs := h (⇑(𝓕 s : 𝓢(ℝ, ℂ))) (𝓕 s : 𝓢(ℝ, ℂ)).integrable ((𝓕 s : 𝓢(ℝ, ℂ)).memLp 2) (hi.symm ▸ s.memLp 4)
    rw [hi] at hs
    let v := M.indicator (⇑(𝓕 s : 𝓢(ℝ, ℂ)))
    have hv : MemLp v 2 := ((𝓕 s : 𝓢(ℝ, ℂ)).memLp 2).indicator hm
    have ep : P (𝓕 (s.toLp 2)) = hv.toLp v := by
      rw [SchwartzMap.toLp_fourier_eq]
      apply Lp.ext
      filter_upwards [hP ((𝓕 s : 𝓢(ℝ, ℂ)).toLp 2), (𝓕 s : 𝓢(ℝ, ℂ)).coeFn_toLp 2,
        hv.coeFn_toLp] with x h1 h2 h3
      rw [h1, h3]
      by_cases hx : x ∈ M <;> simp [v, hx, h2]
    have de : D s = (𝓕⁻ (hv.toLp v) : X 2) := by
      simp only [D, A, ContinuousLinearMap.comp_apply, fourierInvCLM_apply,
        fourierCLM_apply, SchwartzMap.toLpCLM_apply, ep]
    have ed : ⇑(D s) =ᵐ[volume] 𝓕⁻ v := by
      rw [de]
      exact inv_ae v (((𝓕 s : 𝓢(ℝ, ℂ)).integrable (μ := volume)).indicator hm) hv
    refine ⟨hs.1.ae_eq ed.symm, le_trans (le_of_eq (integral_congr_ae ?_)) hs.2⟩
    filter_upwards [ed] with x hx
    exact congrArg (fun z : ℂ => ‖z‖ ^ 4) hx
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] X 4 :=
    { toFun := fun s => (hd s).1.toLp _
      map_add' := by
        intro s t
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        rw [map_add]
        exact Lp.coeFn_add _ _
      map_smul' := by
        intro c s
        change (hd (c • s)).1.toLp _ = c • (hd s).1.toLp _
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        rw [map_smul]
        exact Lp.coeFn_smul _ _ }
  let e : 𝓢(ℝ, ℂ) →ₗ[ℂ] X 4 := (SchwartzMap.toLpCLM ℂ ℂ 4 volume).toLinearMap
  have hdense : DenseRange e := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hn (s : 𝓢(ℝ, ℂ)) : ‖L s‖ ≤ 8 * ‖e s‖ := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    rw [mul_pow, norm_fourth (L s) _ (hd s).1.coeFn_toLp,
      norm_fourth (e s) _ (s.coeFn_toLp 4)]
    norm_num
    exact (hd s).2
  let T := L.extendOfNorm e
  have ht (s : 𝓢(ℝ, ℂ)) : ⇑(A (s.toLp 2)) =ᵐ[volume] ⇑(T (s.toLp 4)) := by
    change ⇑(D s) =ᵐ[volume] ⇑(L.extendOfNorm e (e s))
    rw [LinearMap.extendOfNorm_eq hdense ⟨8, hn⟩]
    exact (hd s).1.coeFn_toLp.symm
  exact ⟨T, fun f g hfg => ⟨P (𝓕 f), hP _, FourExt.transfer A T ht f g hfg⟩⟩

/- A product of two inverse transforms comes from convolution. Thus a
fourfold integral vanishes if no two frequencies on the left sum to two
frequencies on the right. All support conditions below are pointwise. -/
def Good (f : ℝ → ℂ) := Integrable f ∧ MemLp f 2
variable {a b c d : ℝ → ℂ}
set_option maxHeartbeats 1200000 in
lemma Good.cut (ha : Good a) {s : Set ℝ} (hs : MeasurableSet s) :
    Good (s.indicator a) := ⟨ha.1.indicator hs, ha.2.indicator hs⟩
set_option maxHeartbeats 1200000 in
lemma Good.sub (ha : Good a) (hb : Good b) : Good (a - b) :=
  ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩
set_option maxHeartbeats 1200000 in
lemma Good.two (ha : Good a) : MemLp (𝓕⁻ a) 2 := inv_two a ha.1 ha.2
set_option maxHeartbeats 1200000 in
lemma Good.top (ha : Good a) : MemLp (𝓕⁻ a) ⊤ := by
  apply memLp_top_of_bound (continuous_inv a ha.1).aestronglyMeasurable (∫ x, ‖a x‖)
  filter_upwards with x
  rw [Real.fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans (by simp [Circle.norm_smul])

def cv (a b : ℝ → ℂ) := a ⋆[ContinuousLinearMap.mul ℂ ℂ] b
set_option maxHeartbeats 1200000 in
lemma Good.cvGood (ha : Good a) (hb : Good b) : Good (cv a b) := by
  have hi : Integrable (cv a b) := ha.1.integrable_convolution _ hb.1
  refine ⟨hi, (memLp_two_iff_integrable_sq_norm hi.1).mpr ?_⟩
  let C := (∫ x, ‖a x‖ ^ 2) + ∫ x, ‖b x‖ ^ 2
  apply (hi.norm.const_mul C).mono' (by simpa only [sq, Pi.mul_def] using hi.1.norm.mul hi.1.norm)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ha' := (memLp_two_iff_integrable_sq_norm ha.2.1).mp ha.2
  have hb' := (memLp_two_iff_integrable_sq_norm hb.2.1).mp hb.2
  have hb'' : Integrable (fun y => ‖b (x-y)‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (hb.2.comp_measurePreserving (volume.measurePreserving_sub_left x)).1).mp (hb.2.comp_measurePreserving (volume.measurePreserving_sub_left x))
  unfold cv
  rw [convolution_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  dsimp only [C]
  rw [← integral_sub_left_eq_self (fun y => ‖b y‖ ^ 2) volume x, ← integral_add ha' hb'']
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (ha'.add hb'')
  filter_upwards with y
  simp only [ContinuousLinearMap.mul_apply', norm_mul, Pi.add_apply]
  nlinarith [sq_nonneg (‖a y‖ - ‖b (x-y)‖), sq_nonneg ‖a y‖, sq_nonneg ‖b (x-y)‖]

set_option maxHeartbeats 1200000 in
lemma Good.product (ha : Good a) (hb : Good b) (x : ℝ) :
    𝓕⁻ (cv a b) x = 𝓕⁻ a x * 𝓕⁻ b x := by
  simp only [Real.fourierInv_eq_fourier_neg, cv, Real.fourier_mul_convolution_eq ha.1 hb.1]

def quad (a b c d : ℝ → ℂ) (x : ℝ) :=
  (𝓕⁻ a x * 𝓕⁻ b x) * conj (𝓕⁻ c x * 𝓕⁻ d x)

set_option maxHeartbeats 1200000 in
lemma quad_int (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d) :
    Integrable (quad a b c d) := by
  have ht := (hc.cvGood hd).two
  have hu : MemLp (fun x => conj (𝓕⁻ (cv c d) x)) 2 :=
    ht.mono (ht.1.star) (by simp)
  unfold quad; simpa only [Pi.mul_def, ha.product hb, hc.product hd] using
    ((ha.cvGood hb).two.integrable_mul hu)

set_option maxHeartbeats 1200000 in
lemma quad_zero (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d)
    (h : ∀ u v w z, a u ≠ 0 → b v ≠ 0 → c w ≠ 0 → d z ≠ 0 → u + v ≠ w + z) :
    (∫ x, quad a b c d x) = 0 := by
  have ex (f g : ℝ → ℂ) (x : ℝ) (hx : cv f g x ≠ 0) :
      ∃ y, f y ≠ 0 ∧ g (x-y) ≠ 0 := by
    by_contra! hn
    apply hx
    unfold cv
    rw [convolution_def]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    by_cases hy : f y = 0
    · simp [hy]
    · simp [hn y hy]
  have A := ha.cvGood hb
  have B := hc.cvGood hd
  simp only [quad, ← ha.product hb, ← hc.product hd, inv_inner A.1 A.2 B.1 B.2]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx : cv a b x = 0
  · simp [hx]
  by_cases hy : cv c d x = 0
  · simp [hy]
  obtain ⟨y, h₁, h₂⟩ := ex a b x hx
  obtain ⟨z, h₃, h₄⟩ := ex c d x hy
  exact (h y _ z _ h₁ h₂ h₃ h₄ (by ring)).elim

/- The centers grow by a factor of four, while the lengths halve.
For any d strictly between 0 and 1, interpolation between the length bound
and the oscillatory integral bound gives decay of order (1 + |x|)⁻ᵈ. -/
def center (i : ℕ) : ℝ := 8 * 4 ^ i
def width (i : ℕ) : ℝ := (1/2:ℝ)^i
def band (i : ℕ) := Icc (center i) (center i + width i)
def bands := ⋃ i, band i

set_option maxHeartbeats 1200000 in
lemma center_gap (i j : ℕ) (h : i < j) : center i + 4 ≤ center j := by
  have a : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
  have b : (4 : ℝ) ^ (i+1) ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at b
  unfold _root_.center
  linarith

set_option maxHeartbeats 1200000 in
lemma width_le (i : ℕ) : width i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
lemma width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

set_option maxHeartbeats 1200000 in
lemma band_meas (i : ℕ) : MeasurableSet (band i) := measurableSet_Icc

set_option maxHeartbeats 1200000 in
lemma band_disj : Pairwise (Function.onFun Disjoint band) := by
  have aux : ∀ i j, i < j → Disjoint (band i) (band j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.2, hy.1, width_le i, center_gap i j hij]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

set_option maxHeartbeats 1200000 in
lemma band_vol (i : ℕ) : volume (band i) = ENNReal.ofReal (width i) := by
  simp [band, Real.volume_Icc]

set_option maxHeartbeats 1200000 in
lemma bands_finite : volume bands < ⊤ := by
  rw [bands, measure_iUnion band_disj band_meas]
  simp_rw [band_vol]
  have h : Summable width := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact h.tsum_ofReal_lt_top

private def oscill (x t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * t)

set_option maxHeartbeats 1200000 in
private lemma oscill_norm (x t : ℝ) : ‖oscill x t‖ = 1 := by
  simp [oscill, Complex.norm_exp]

set_option maxHeartbeats 1200000 in
private lemma oscill_est (x : ℝ) (i : ℕ) :
    ‖∫ t in band i, oscill x t‖ * ‖x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  let c := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by positivity) hx)) Complex.I_ne_zero
  have hc' : ‖c‖ = 2 * Real.pi * ‖x‖ := by
    simp [c, Real.norm_of_nonneg Real.pi_pos.le]
  have h : (∫ t in band i, oscill x t) =
      (oscill x (center i + width i) - oscill x (center i)) / c := by
    rw [band, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (le_add_of_nonneg_right (width_pos i).le)]
    exact integral_exp_mul_complex hc
  rw [h, norm_div, div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hc), hc', one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [oscill_norm, oscill_norm]
  linarith [Real.pi_gt_three]

set_option maxHeartbeats 1200000 in
private lemma oscill_interp (x : ℝ) (i : ℕ) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ‖∫ t in band i, oscill x t‖ ≤
      width i ^ (1 - d) * (2 : ℝ) ^ d * (1 + ‖x‖) ^ (-d) := by
  let y := ‖∫ t in band i, oscill x t‖
  have hy : 0 ≤ y := norm_nonneg _
  have hyw : y ≤ width i := by
    refine (norm_setIntegral_le_of_norm_le_const (C := 1)
      (show volume (band i) < ⊤ by rw [band_vol]; exact ENNReal.ofReal_lt_top)
      (fun t _ => (oscill_norm x t).le)).trans ?_
    rw [one_mul, Measure.real, band_vol, ENNReal.toReal_ofReal (width_pos i).le]
  have h : y * (1 + ‖x‖) ≤ 2 := by
    have hx : y * ‖x‖ ≤ 1 := oscill_est x i
    linarith [width_le i]
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change y * _ ≤ _
  calc
    _ = y ^ (1-d) * (y * (1+‖x‖)) ^ d := by
      rw [Real.mul_rpow hy (by positivity), ← mul_assoc,
        ← Real.rpow_add_of_nonneg hy (by linarith) hd.le, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hy hyw (by linarith))
      (Real.rpow_le_rpow (by positivity) h hd.le) (by positivity)
      (Real.rpow_nonneg (width_pos i).le _)

set_option maxHeartbeats 1200000 in
private lemma kernel_bound (x : ℝ) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ‖𝓕⁻ (bands.indicator (fun _ : ℝ => (1 : ℂ))) x‖ ≤
      ((∑' i, width i ^ (1 - d)) * (2 : ℝ) ^ d) * (1 + ‖x‖) ^ (-d) := by
  have hsum : Summable (fun i => width i ^ (1-d)) := by
    have eq : ∀ i, width i ^ (1-d) = ((1/2 : ℝ) ^ (1-d)) ^ i := by
      intro i
      rw [width, ← Real.rpow_natCast_mul (by norm_num), mul_comm (i:ℝ),
        Real.rpow_mul_natCast (by norm_num)]
    simp_rw [eq]
    exact summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  have hm : MeasurableSet bands := MeasurableSet.iUnion band_meas
  have hi : IntegrableOn (oscill x) bands := by
    apply (integrableOn_const (C := (1 : ℝ)) bands_finite.ne).mono'
    · unfold oscill
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact Filter.Eventually.of_forall fun t => (oscill_norm x t).le
  have he : 𝓕⁻ (bands.indicator (fun _ : ℝ => (1 : ℂ))) x =
      ∫ t in bands, oscill x t := by
    rw [Real.fourierInv_eq', ← integral_indicator hm]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ bands
    · simp only [Set.indicator_of_mem ht, smul_eq_mul, mul_one, Real.inner_apply, oscill]
      congr 1
      push_cast
      ring
    · simp [ht]
  rw [he, bands, integral_iUnion band_meas band_disj hi]
  have hs := (hsum.mul_right ((2:ℝ)^d)).mul_right ((1+‖x‖)^(-d))
  have hle := fun i => oscill_interp x i hd hd'
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hle hs
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hle hs).trans_eq ?_)
  rw [tsum_mul_right, tsum_mul_right]

set_option maxHeartbeats 1200000 in
lemma bands_spec : MeasurableSet bands ∧ 0 < volume bands ∧ volume bands < ⊤ ∧
    (∀ r : ℝ, 0 < r → 0 < volume (bands \ Set.Icc (-r) r)) ∧
    (∀ q : ENNReal, 1 < q → q < ⊤ →
      MemLp (𝓕⁻ (bands.indicator (fun _ : ℝ => (1 : ℂ)))) q volume) := by
  have hm : MeasurableSet bands := MeasurableSet.iUnion band_meas
  have hp (i : ℕ) : 0 < volume (band i) := by
    rw [band_vol]
    exact ENNReal.ofReal_pos.mpr (width_pos i)
  refine ⟨hm, (hp 0).trans_le (measure_mono (subset_iUnion band 0)), bands_finite, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt r (show (1:ℝ) < 4 by norm_num)
    refine (hp i).trans_le (measure_mono ?_)
    intro x hx
    refine ⟨subset_iUnion band i hx, fun h => ?_⟩
    have hx' : 8 * (4:ℝ)^i ≤ x := hx.1
    linarith [h.2]
  intro q hq hqt
  have hqr : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt.ne hq
  have hpos : 0 < q.toReal := zero_lt_one.trans hqr
  let d := (q.toReal + 1) / (2 * q.toReal)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := by
    unfold d
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hprod : 1 < d * q.toReal := by
    unfold d
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hf : Integrable (bands.indicator (fun _ : ℝ => (1 : ℂ))) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const bands_finite.ne)
  have hc : Continuous (𝓕⁻ (bands.indicator (fun _ : ℝ => (1 : ℂ)))) := by
    exact continuous_inv _ hf
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable (by exact ne_of_gt (zero_lt_one.trans hq)) hqt.ne]
  let C := (∑' i, width i ^ (1-d)) * (2:ℝ)^d
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg fun i =>
    Real.rpow_nonneg (width_pos i).le _) (by positivity)
  have hint : Integrable (fun x : ℝ => (1+‖x‖)^(-(d * q.toReal))) :=
    integrable_one_add_norm (by simpa using hprod)
  apply (hint.const_mul (C ^ q.toReal)).mono'
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow (norm_nonneg _) (kernel_bound x hd hd') ENNReal.toReal_nonneg).trans_eq ?_
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity), neg_mul]
set_option maxHeartbeats 1200000 in
private lemma band_dominates {i j k : ℕ} (hi : i < k) (hj : j < k)
    {u v w : ℝ} (hu : u ∈ band i) (hv : v ∈ band j) (hw : w ∈ band k) :
    u + v < w := by
  have hi' : (4:ℝ)^(i+1) ≤ 4^k := pow_le_pow_right₀ (by norm_num) hi
  have hj' : (4:ℝ)^(j+1) ≤ 4^k := pow_le_pow_right₀ (by norm_num) hj
  rw [pow_succ] at hi' hj'
  have h : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have a : u ≤ 8 * 4^i + width i := hu.2
  have b : v ≤ 8 * 4^j + width j := hv.2
  have c : 8 * (4:ℝ)^k ≤ w := hw.1
  linarith [width_le i, width_le j]

set_option maxHeartbeats 1200000 in
private lemma band_pairs {i j k l : ℕ} {u v w z : ℝ}
    (hu : u ∈ band i) (hv : v ∈ band j) (hw : w ∈ band k) (hz : z ∈ band l)
    (he : u + v = w + z) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have pos : ∀ {a : ℕ} {x : ℝ}, x ∈ band a → 0 < x := by
    intro a x hx
    exact lt_of_lt_of_le (show 0 < 8 * (4:ℝ)^a by positivity) hx.1
  have hm : max i j = max k l := by
    rcases lt_trichotomy (max i j) (max k l) with h|h|h
    · rcases lt_max_iff.mp h with h|h <;> obtain ⟨a,b⟩ := max_lt_iff.mp h
      · linarith [band_dominates a b hu hv hw, pos hz]
      · linarith [band_dominates a b hu hv hz, pos hw]
    · exact h
    · rcases lt_max_iff.mp h with h|h <;> obtain ⟨a,b⟩ := max_lt_iff.mp h
      · linarith [band_dominates a b hw hz hu, pos hv]
      · linarith [band_dominates a b hw hz hv, pos hu]
  have aux : ∀ a b : ℕ, a < b → center a + 4 ≤ center b := center_gap
  have h₁ := width_le i
  have h₂ := width_le j
  have h₃ := width_le k
  have h₄ := width_le l
  obtain ⟨u1,u2⟩ := hu
  obtain ⟨v1,v2⟩ := hv
  obtain ⟨w1,w2⟩ := hw
  obtain ⟨z1,z2⟩ := hz
  by_cases hik : i = k
  · left
    subst k
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy j l with h|h|h
    · linarith [aux j l h]
    · exact h
    · linarith [aux l j h]
  by_cases hil : i = l
  · right
    subst l
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy j k with h|h|h
    · linarith [aux j k h]
    · exact h
    · linarith [aux k j h]
  have : j = k ∨ j = l := by omega
  rcases this with e|e
  · subst k
    rcases lt_or_gt_of_ne hil with h|h
    · linarith [aux i l h]
    · linarith [aux l i h]
  · subst l
    rcases lt_or_gt_of_ne hik with h|h
    · linarith [aux i k h]
    · linarith [aux k i h]

set_option maxHeartbeats 1200000 in
lemma band_sum (s : Finset ℕ) (g : ℕ → ℝ → ℂ) (hg : ∀ i, Good (g i))
    (hs : ∀ i x, g i x ≠ 0 → x ∈ band i) :
    (∫ x, ‖∑ i ∈ s, 𝓕⁻ (g i) x‖ ^ 4) ≤ 2 * ∫ x, (∑ i ∈ s, ‖𝓕⁻ (g i) x‖ ^ 2)^2 := by
  let t := s ×ˢ s
  let F (p : ℕ × ℕ) (x : ℝ) := 𝓕⁻ (g p.1) x * 𝓕⁻ (g p.2) x
  let K (p q : ℕ × ℕ) (x : ℝ) := (F p x * conj (F q x)).re
  let D (p : ℕ × ℕ) := ∫ x, K p p x
  have ki (p q : ℕ × ℕ) : Integrable (K p q) :=
    (quad_int (hg p.1) (hg p.2) (hg q.1) (hg q.2)).re
  have kd (p : ℕ × ℕ) (x : ℝ) : K p p x = ‖F p x‖^2 := by
    simp only [K, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have dp (p : ℕ × ℕ) : 0 ≤ D p :=
    integral_nonneg fun x => by rw [kd]; positivity
  have row (p q : ℕ × ℕ) : (∫ x, K p q x) ≤
      (if q = p then D p else 0) + (if q = p.swap then D p else 0) := by
    by_cases h : q = p
    · subst q
      rw [if_pos rfl]
      apply le_add_of_nonneg_right; split; exact dp p; exact le_rfl
    by_cases h' : q = p.swap
    · rw [if_neg h, if_pos h', zero_add, h']
      have e : F p.swap = F p := by ext1 x; exact mul_comm _ _
      simp [K, e, D]
    rw [if_neg h, if_neg h', zero_add]
    have z := quad_zero (hg p.1) (hg p.2) (hg q.1) (hg q.2) (by
      intro u v w z hu hv hw hz he
      rcases band_pairs (hs _ _ hu) (hs _ _ hv) (hs _ _ hw) (hs _ _ hz) he with e|e
      · exact h (Prod.ext e.1.symm e.2.symm)
      · exact h' (Prod.ext e.2.symm e.1.symm))
    have r := integral_re (quad_int (hg p.1) (hg p.2) (hg q.1) (hg q.2))
    rw [z, map_zero] at r
    exact r.le
  have a (x : ℝ) : ‖∑ i ∈ s, 𝓕⁻ (g i) x‖ ^ 4 = ∑ p ∈ t, ∑ q ∈ t, K p q x := by
    have e : (∑ p ∈ t, F p x) = (∑ i ∈ s, 𝓕⁻ (g i) x) * ∑ i ∈ s, 𝓕⁻ (g i) x := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    have u : (∑ p ∈ t, ∑ q ∈ t, K p q x) =
        ((∑ p ∈ t, F p x) * conj (∑ q ∈ t, F q x)).re := by
      simp only [K, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    rw [u, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, e, norm_mul]
    ring
  have b (x : ℝ) : (∑ i ∈ s, ‖𝓕⁻ (g i) x‖ ^ 2)^2 = ∑ p ∈ t, K p p x := by
    simp only [sq, Finset.sum_mul_sum, t, Finset.sum_product, kd, F, norm_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [a, b]
  rw [integral_finsetSum t (fun p _ => integrable_finsetSum t (fun q _ => ki p q)),
    integral_finsetSum t (fun p _ => ki p p), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [integral_finsetSum t (fun q _ => ki p q)]
  refine (Finset.sum_le_sum (fun q _ => row p q)).trans ?_
  have hp' : p.swap ∈ t := by
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2, (Finset.mem_product.mp hp).1⟩
  simp [Finset.sum_add_distrib, hp, hp', two_mul, D]
open Filter Topology in
set_option maxHeartbeats 1200000 in
lemma band_limit (f : ℝ → ℂ) (hf : Integrable f) (hf2 : MemLp f 2) (C : ℝ)
    (h : ∀ s : Finset ℕ, (∫ x, ‖∑ i ∈ s, 𝓕⁻ ((band i).indicator f) x‖ ^ 4) ≤ C) :
    MemLp (𝓕⁻ (bands.indicator f)) 4 ∧ (∫ x, ‖𝓕⁻ (bands.indicator f) x‖ ^ 4) ≤ C := by
  have hi (u : ℝ → ℂ) (hu : MemLp u 2) (ht : MemLp u ⊤) :
      Integrable (fun x => ‖u x‖ ^ 4) := by
    have hh : MemLp (u * u) 2 := hu.mul ht
    have e : (fun x => ‖u x‖ ^ 4) = (fun x => ‖(u * u) x‖ ^ 2) := by
      ext1 x
      rw [Pi.mul_apply, norm_mul]
      ring
    rw [e]
    exact (memLp_two_iff_integrable_sq_norm hh.1).mp hh
  have hg : Good f := ⟨hf, hf2⟩
  have hb := hg.cut bands_spec.1
  have hbi := hi _ hb.two hb.top
  have hgi (i : ℕ) := hg.cut (band_meas i)
  let F (s : Finset ℕ) (x : ℝ) := ∑ i ∈ s, 𝓕⁻ ((band i).indicator f) x
  have hFi (s : Finset ℕ) : Integrable (fun x => ‖F s x‖ ^ 4) :=
    hi (F s) (memLp_finsetSum s (f := fun i => 𝓕⁻ ((band i).indicator f)) fun i _ => (hgi i).two)
      (memLp_finsetSum s (f := fun i => 𝓕⁻ ((band i).indicator f)) fun i _ => (hgi i).top)
  have hh (x : ℝ) : Tendsto (fun s => F s x) atTop (𝓝 (𝓕⁻ (bands.indicator f) x)) := by
    have e (S : Set ℝ) (hs : MeasurableSet S) : 𝓕⁻ (S.indicator f) x =
        ∫ t in S, Real.fourierChar (t * x) • f t := by
      rw [Real.fourierInv_eq, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards with t
      by_cases h : t ∈ S <;> simp [h, mul_comm]
    have hfi : Integrable (fun t => Real.fourierChar (t*x) • f t) := by
      simpa only [Real.inner_apply, mul_neg, neg_neg] using
        (Real.fourierIntegral_convergent_iff (-x)).mpr hf
    simp only [F, e _ bands_spec.1, fun i => e _ (band_meas i)]
    exact hasSum_integral_iUnion band_meas band_disj hfi.integrableOn
  have hc : 0 ≤ C := by simpa using h ∅
  refine ⟨(integrable_norm_rpow_iff hb.two.1 (by norm_num : (4:ENNReal) ≠ 0)
    (by finiteness)).mp (by norm_num; exact hbi), ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hc, ofReal_integral_eq_lintegral_ofReal hbi
    (Eventually.of_forall fun x => by dsimp; positivity)]
  let G (s : Finset ℕ) (x : ℝ) := ENNReal.ofReal (‖F s x‖ ^ 4)
  have he (x : ℝ) : liminf (fun s => G s x) atTop =
      ENNReal.ofReal (‖𝓕⁻ (bands.indicator f) x‖ ^ 4) :=
    (ENNReal.tendsto_ofReal ((hh x).norm.pow 4)).liminf_eq
  simp_rw [← he]
  refine (lintegral_liminf_le' (f := G) (u := atTop) (μ := volume) (fun s => (hFi s).1.aemeasurable.ennreal_ofReal)).trans ?_
  apply liminf_le_of_frequently_le'
  apply Frequently.of_forall
  intro s
  dsimp [G]
  rw [← ofReal_integral_eq_lintegral_ofReal (hFi s)
    (Eventually.of_forall fun x => by dsimp; positivity)]
  exact ENNReal.ofReal_le_ofReal (h s)


/- Crop a family of frequency windows at possibly different thresholds,
all in the same direction. Writing g for the retained parts in physical
space, the square of ∑ gᵢ conj(fᵢ - gᵢ) has integral zero by separation.
Keeping its real part in the pointwise inequality gives a uniform bound. -/
set_option maxHeartbeats 1200000 in
lemma point_half (s : Finset ℕ) (g f : ℕ → ℂ) :
    (∑ i ∈ s, ‖g i‖ ^ 2)^2 ≤ 4 * (∑ i ∈ s, ‖f i‖ ^ 2)^2 +
      4 * ((∑ i ∈ s, g i * conj (f i - g i))^2).re := by
  let z := ∑ i ∈ s, g i * conj (f i - g i)
  let q := ∑ i ∈ s, ‖g i‖ ^ 2
  let r := ∑ i ∈ s, ‖f i‖ ^ 2
  have e : (q : ℂ) + z = ∑ i ∈ s, g i * conj (f i) := by
    simp only [q, z, Complex.ofReal_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    ring
  have h : ‖(q : ℂ) + z‖ ^ 2 ≤ q * r := by
    rw [e]
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖g i‖) (fun i => ‖f i‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa using norm_sum_le s (fun i => g i * conj (f i))
  change q^2 ≤ 4 * r^2 + 4 * (z^2).re
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.add_im, Complex.ofReal_im, zero_add] at h
  rw [show z^2 = z*z by ring, Complex.mul_re]
  nlinarith [sq_nonneg (q - 2*r), sq_nonneg (q + 2*z.re)]

def energy (s : Finset ℕ) (g : ℕ → ℝ → ℂ) (x : ℝ) :=
  (∑ i ∈ s, ‖𝓕⁻ (g i) x‖ ^ 2)^2

set_option maxHeartbeats 1200000 in
lemma energy_int (s : Finset ℕ) {g : ℕ → ℝ → ℂ} (hg : ∀ i, Good (g i)) :
    Integrable (energy s g) := by
  have h : MemLp (fun x => ∑ i ∈ s, ‖𝓕⁻ (g i) x‖ ^ 2) 2 := by
    apply memLp_finsetSum s (f := fun i x => ‖𝓕⁻ (g i) x‖ ^ 2)
    intro i _
    simp only [sq]
    exact (hg i).two.norm.mul (hg i).top.norm
  unfold energy; simpa only [sq, Pi.mul_def] using h.integrable_mul h

set_option maxHeartbeats 1200000 in
lemma half_est (s : Finset ℕ) {g f : ℕ → ℝ → ℂ}
    (hg : ∀ i, Good (g i)) (hf : ∀ i, Good (f i))
    (sep : ∀ i j u v w z, g i u ≠ 0 → g j v ≠ 0 →
      (f i - g i) w ≠ 0 → (f j - g j) z ≠ 0 → u + v ≠ w + z) :
    (∫ x, energy s g x) ≤ 4 * ∫ x, energy s f x := by
  let b := fun i => f i - g i
  have hb (i) : Good (b i) := (hf i).sub (hg i)
  let U := fun x => (∑ i ∈ s, 𝓕⁻ (g i) x * conj (𝓕⁻ (b i) x))^2
  have eu : U = fun x => ∑ i ∈ s, ∑ j ∈ s, quad (g i) (g j) (b i) (b j) x := by
    funext x
    simp only [U, sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [quad, map_mul]
    ring
  have hi (i j) := quad_int (hg i) (hg j) (hb i) (hb j)
  have hu : Integrable U := by
    rw [eu]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have hz : (∫ x, U x) = 0 := by
    rw [eu, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact Finset.sum_eq_zero fun j _ => quad_zero (hg i) (hg j) (hb i) (hb j) (sep i j)
  have bx (i : ℕ) (x : ℝ) : 𝓕⁻ (b i) x = 𝓕⁻ (f i) x - 𝓕⁻ (g i) x := by
    have he : 𝓕⁻ (b i + g i) = (𝓕⁻ (b i) : ℝ → ℂ) + 𝓕⁻ (g i) :=
      VectorFourier.fourierIntegral_add (L := -innerₗ ℝ) Real.continuous_fourierChar
        (innerSL ℝ (E := ℝ)).continuous₂.neg (hb i).1 (hg i).1
    rw [show b i + g i = f i from sub_add_cancel _ _] at he
    rw [he, Pi.add_apply, add_sub_cancel_right]
  have h : (∫ x, energy s g x) ≤ ∫ x, 4 * energy s f x + 4 * RCLike.re (U x) := by
    apply integral_mono (energy_int s hg)
      (((energy_int s hf).const_mul 4).add (hu.re.const_mul 4))
    intro x
    simp only [energy, U, bx]
    exact point_half s (fun i => 𝓕⁻ (g i) x) (fun i => 𝓕⁻ (f i) x)
  rw [integral_add ((energy_int s hf).const_mul 4) (hu.re.const_mul 4),
    integral_const_mul, integral_const_mul, integral_re hu, hz] at h
  simpa using h

/- Average a fixed box over disjoint unit intervals. The resulting
windows are identically one on those intervals. Cauchy--Schwarz and
Plancherel control the sum of squares by a single convolution. -/
namespace Win
open scoped RealInnerProductSpace
open Filter

private def B : ℝ → ℂ := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ))
set_option maxHeartbeats 1200000 in
private lemma Bi : Integrable B := by
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
set_option maxHeartbeats 1200000 in
private lemma Bm : Measurable B := measurable_const.indicator measurableSet_Icc
set_option maxHeartbeats 1200000 in
private lemma Bn (u : ℝ) : ‖B u‖ ≤ 1 := by
  by_cases h : u ∈ Icc (-1 : ℝ) 1 <;> simp [B,h]
private def W (a z : ℝ) := ∫ t in Icc a (a+1), B (t-z)
set_option maxHeartbeats 1200000 in
private lemma Wm (a : ℝ) : StronglyMeasurable (W a) := by
  exact (Bm.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.integral_prod_right'
set_option maxHeartbeats 1200000 in
private lemma vol (a : ℝ) : volume.real (Icc a (a+1)) = 1 := by
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring
set_option maxHeartbeats 1200000 in
private lemma Wn (a z : ℝ) : ‖W a z‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc a (a+1)) := integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun t => norm_nonneg _)) h
    (Eventually.of_forall (fun t => Bn (t-z)))).trans ?_
  rw [setIntegral_const, vol, one_smul]
set_option maxHeartbeats 1200000 in
private lemma We (a z : ℝ) (ha : a ≤ z) (hz : z ≤ a+1) : W a z = 1 := by
  unfold W
  calc
    _ = ∫ _ in Icc a (a+1), (1:ℂ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact indicator_of_mem (show t-z ∈ Icc (-1:ℝ) 1 from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩) _
    _ = _ := by rw [setIntegral_const, vol, one_smul]

set_option maxHeartbeats 1200000 in
private lemma mean (G : ℝ → ℂ) (hG : Integrable G) (h2 : MemLp G 2) (a : ℝ) :
    ‖∫ t in Icc a (a+1), G t‖ ^ 2 ≤ ∫ t in Icc a (a+1), ‖G t‖ ^ 2 := by
  let A := Icc a (a+1)
  let m := ∫ t in A, ‖G t‖
  have hm : ‖∫ t in A, G t‖ ≤ m := norm_integral_le_integral_norm _
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
  have hconst : IntegrableOn (fun _ : ℝ => m^2) A := integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hi := (memLp_two_iff_integrable_sq_norm hG.1).mp h2
  have h := integral_mono (μ := volume.restrict A) (hG.norm.integrableOn.const_mul (2*m))
    (hi.integrableOn.add hconst) (fun t => by dsimp; nlinarith [sq_nonneg (‖G t‖ - m)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hi.integrableOn hconst, setIntegral_const,
    show volume.real A = 1 from vol a, one_smul] at h
  change 2*m*m ≤ (∫ t in A, ‖G t‖ ^ 2) + m^2 at h
  linarith

set_option maxHeartbeats 1200000 in
private lemma bound2 (g : ℝ → ℂ) (hg : Integrable g) (C : ℝ) (hb : ∀ t, ‖g t‖ ≤ C) :
    MemLp g 2 := by
  apply (memLp_two_iff_integrable_sq_norm hg.1).mpr
  simpa only [sq] using hg.norm.mul_bdd hg.norm.1
    (c := C) (Eventually.of_forall fun t => by simpa using hb t)

private def modf (f : ℝ → ℂ) (x z : ℝ) := Real.fourierChar ⟪z, x⟫ • f z

set_option maxHeartbeats 1200000 in
private lemma point (f : ℝ → ℂ) (hf : Integrable f) (s : Finset ℕ)
    (c : ℕ → ℝ) (hc : ∀ i j, i < j → c i + 4 ≤ c j) (x : ℝ) :
    (∑ i ∈ s, ‖𝓕⁻ (fun z => f z * W (c i) z) x‖ ^ 2) ≤
      ∫ y, ‖𝓕⁻ B y‖ ^ 2 * ‖𝓕⁻ f (x+y)‖ ^ 2 := by
  have hmod : Integrable (modf f x) := by
    unfold modf
    simpa using (Real.fourierIntegral_convergent_iff (-x)).mpr hf
  let G := convolution (modf f x) B (ContinuousLinearMap.mul ℂ ℂ)
  have hG : Integrable G := hmod.integrable_convolution _ Bi
  have h2 : MemLp G 2 := by
    refine bound2 G hG (∫ z, ‖modf f x z‖) (fun t => ?_)
    change ‖∫ z, modf f x z * B (t-z)‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) hmod.norm (Eventually.of_forall fun z => ?_))
    dsimp only
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Bn _)
  have rep (a : ℝ) : 𝓕⁻ (fun z => f z * W a z) x = ∫ t in Icc a (a+1), G t := by
    have hint : Integrable (fun p : ℝ × ℝ => modf f x p.1 * B (p.2-p.1))
        (volume.prod (volume.restrict (Icc a (a+1)))) := by
      have h1 : IntegrableOn (fun _ : ℝ => (1:ℂ)) (Icc a (a+1)) := integrableOn_const (isCompact_Icc.measure_lt_top.ne)
      have hi := hmod.mul_prod h1
      simp only [mul_one] at hi
      exact hi.mul_bdd (Bm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall fun p => Bn (p.2-p.1))
    rw [Real.fourierInv_eq]
    change _ = ∫ t in Icc a (a+1), ∫ z, modf f x z * B (t-z)
    rw [← integral_integral_swap (f := fun z t => modf f x z * B (t-z)) hint]
    apply integral_congr_ae
    filter_upwards with z
    rw [integral_const_mul]
    simp [W, modf, Circle.smul_def, mul_assoc]
  let A := fun i => Icc (c i) (c i+1)
  have hd : Set.Pairwise (↑s) (fun i j => Disjoint (A i) (A j)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · linarith [hc i j h, hi.2, hj.1]
    · linarith [hc j i h, hj.2, hi.1]
  have hi := (memLp_two_iff_integrable_sq_norm hG.1).mp h2
  simp_rw [rep]
  refine (Finset.sum_le_sum (s := s) (fun i _ => mean G hG h2 (c i))).trans ?_
  rw [← integral_biUnion_finset s (s := A) (fun i _ => measurableSet_Icc) hd
    (fun _ _ => hi.integrableOn)]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun t => sq_nonneg _)).trans ?_
  rw [← inv_norm G hG h2]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with y
  have hm : 𝓕⁻ (modf f x) y = 𝓕⁻ f (x+y) := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    simp_rw [modf, inner_add_right, add_comm (inner ℝ _ x), AddChar.map_add_eq_mul, mul_smul]
  rw [Real.fourierInv_eq_fourier_neg, show 𝓕 G (-y) = _ from
    Real.fourier_mul_convolution_eq hmod Bi (-y), ← Real.fourierInv_eq_fourier_neg,
    ← Real.fourierInv_eq_fourier_neg, hm, norm_mul, mul_pow, mul_comm]
end Win

open Filter in
set_option maxHeartbeats 1200000 in
lemma window_estimate (f : ℝ → ℂ) (hf : Integrable f) (hf2 : MemLp f 2)
    (hf4 : MemLp (𝓕⁻ f) 4) (s : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ i j, i < j → c i + 4 ≤ c j) :
    ∃ F : ℕ → ℝ → ℂ, (∀ i, Integrable (F i) ∧ MemLp (F i) 2 ∧
      ∀ x, c i ≤ x → x ≤ c i + 1 → F i x = f x) ∧
      (∫ x, (∑ i ∈ s, ‖𝓕⁻ (F i) x‖ ^ 2)^2) ≤ 16 * ∫ x, ‖𝓕⁻ f x‖ ^ 4 := by
  refine ⟨fun i z => f z * Win.W (c i) z, ?_, ?_⟩
  · intro i
    have hi := hf.mul_bdd (Win.Wm (c i)).aestronglyMeasurable
      (Eventually.of_forall fun z => Win.Wn (c i) z)
    refine ⟨hi, hf2.of_le hi.1 (Eventually.of_forall fun z => ?_), fun x hx hx' => ?_⟩
    · change ‖f z * Win.W (c i) z‖ ≤ ‖f z‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Win.Wn _ _)
    · simp only [Win.We _ _ hx hx', mul_one]
  let w := fun y => ‖𝓕⁻ Win.B y‖ ^ 2
  let u := fun z => ‖𝓕⁻ f z‖ ^ 2
  have hw0 (y : ℝ) : 0 ≤ w y := sq_nonneg _
  have hu0 (z : ℝ) : 0 ≤ u z := sq_nonneg _
  have hwc : Continuous w := (continuous_inv _ Win.Bi).norm.pow 2
  have huc : Continuous u := (continuous_inv _ hf).norm.pow 2
  have hB2 := Win.bound2 _ Win.Bi 1 Win.Bn
  have hw : Integrable w := (memLp_two_iff_integrable_sq_norm
    (continuous_inv _ Win.Bi).aestronglyMeasurable).mp (inv_two _ Win.Bi hB2)
  have hw2 : (∫ y, w y) = 2 := by
    unfold w
    rw [inv_norm _ Win.Bi hB2]
    have ew : (fun y => ‖Win.B y‖ ^ 2) = (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) := by
      ext y
      by_cases h : y ∈ Icc (-1:ℝ) 1 <;> simp [Win.B,h]
    rw [ew, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
    norm_num
  have hu4 : Integrable (fun z => u z ^ 2) := by
    have h4 : MemLp (𝓕⁻ f) (↑(4:ℕ)) := by norm_num; exact hf4
    simpa only [u, ← pow_mul, show 2*2 = (4:ℕ) from rfl] using
      h4.integrable_norm_pow (by decide)
  let K := fun x y => w y * u (x+y)^2
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hkc : Continuous (Function.uncurry K) := by unfold K Function.uncurry; fun_prop
    refine (integrable_prod_iff' hkc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y => (hu4.comp_add_right y).const_mul (w y)
    · simp only [Function.uncurry, K, Real.norm_of_nonneg (mul_nonneg (hw0 _) (sq_nonneg _)),
        integral_const_mul, integral_add_right_eq_self (fun z => u z ^ 2)]
      exact hw.mul_const _
  have est (x : ℝ) : (∫ y, w y * u (x+y))^2 ≤ 2 * ∫ y, K x y := by
    let C := ∫ z, ‖f z‖
    have hb (z : ℝ) : u z ≤ C^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Real.fourierInv_eq]
      simpa only [Circle.norm_smul] using
        (norm_integral_le_integral_norm (fun v => Real.fourierChar (inner ℝ v z) • f v))
    have h1 : Integrable (fun y => w y * u (x+y)) :=
      hw.mul_bdd (huc.comp (continuous_const (y := x) |>.add continuous_id)).aestronglyMeasurable
        (c := C^2) (Eventually.of_forall fun y => by
          change ‖u (x+y)‖ ≤ C^2
          rw [Real.norm_of_nonneg (hu0 _)]; exact hb _)
    have h2 : Integrable (K x) :=
      hw.mul_bdd ((huc.comp (continuous_const (y := x) |>.add continuous_id)).pow 2).aestronglyMeasurable
        (c := (C^2)^2) (Eventually.of_forall fun y => by
          change ‖u (x+y)^2‖ ≤ (C^2)^2
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hu0 _) (hb _) _)
    let m := ∫ y, w y * u (x+y)
    have h := integral_mono (h1.const_mul (4*m)) ((h2.const_mul 4).add (hw.const_mul (m^2)))
      (fun y => by
        change 4*m*(w y * u (x+y)) ≤ 4*(w y*u (x+y)^2) + m^2*w y
        nlinarith [mul_nonneg (hw0 y) (sq_nonneg (2*u (x+y)-m))])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add (h2.const_mul 4) (hw.const_mul (m^2)),
      integral_const_mul, integral_const_mul, hw2] at h
    unfold m at h
    linarith
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (hK.integral_prod_left.const_mul 2) (Eventually.of_forall fun x =>
      (pow_le_pow_left₀ (by positivity) (Win.point f hf s c hc x) 2).trans (est x))).trans ?_
  change (∫ x, 2 * ∫ y, K x y) ≤ _
  rw [integral_const_mul, integral_integral_swap hK]
  simp only [K, integral_const_mul, integral_add_right_eq_self (fun z => u z ^ 2),
    integral_mul_const, hw2]
  simp only [u, ← pow_mul, show 2*2 = (4:ℕ) from rfl]
  linarith [show 0 ≤ ∫ x, ‖𝓕⁻ f x‖ ^ 4 from integral_nonneg fun _ => by positivity]


/- Combine the window bound, two one-sided cuts and the disjoint pair
sum estimate. We use 8⁴ as a convenient upper bound on the fourth moment
ratio, uniformly over all finite subfamilies. -/
set_option maxHeartbeats 1200000 in
lemma finite_est (s : Finset ℕ) (f : ℝ → ℂ) (hf : Good f) (hf4 : MemLp (𝓕⁻ f) 4) :
    (∫ x, ‖∑ i ∈ s, 𝓕⁻ ((band i).indicator f) x‖ ^ 4) ≤ 4096 * ∫ x, ‖𝓕⁻ f x‖ ^ 4 := by
  obtain ⟨F, hF, he⟩ := window_estimate f hf.1 hf.2 hf4 s _root_.center center_gap
  have hF' (i) : Good (F i) := ⟨(hF i).1, (hF i).2.1⟩
  let G := fun i => (Ici (_root_.center i)).indicator (F i)
  let H := fun i => (band i).indicator f
  have hg (i) : Good (G i) := (hF' i).cut measurableSet_Ici
  have hh (i) : Good (H i) := hf.cut (band_meas i)
  have e1 : (∫ x, energy s G x) ≤ 4 * ∫ x, energy s F x := by
    apply half_est s hg hF'
    intro i j u v w z hu hv hw hz
    have pos (k t) (ht : G k t ≠ 0) : _root_.center k ≤ t :=
      Classical.byContradiction fun h => ht (indicator_of_notMem (s := Ici _) h _)
    have neg (k t) (ht : (F k - G k) t ≠ 0) : t < _root_.center k := by
      by_contra! h
      exact ht (by simp [G, h])
    linarith [pos i u hu, pos j v hv, neg i w hw, neg j z hz]
  have e2 : (∫ x, energy s H x) ≤ 4 * ∫ x, energy s G x := by
    apply half_est s hh hg
    intro i j u v w z hu hv hw hz
    have pos (k t) (ht : H k t ≠ 0) : t ≤ _root_.center k + width k :=
      (show t ∈ band k from Classical.byContradiction fun h => ht (indicator_of_notMem h _)).2
    have neg (k t) (ht : (G k - H k) t ≠ 0) : _root_.center k + width k < t := by
      by_contra! h
      apply ht
      by_cases h' : _root_.center k ≤ t
      · have eq := (hF k).2.2 t h' (by linarith [width_le k])
        simp [H, G, band, h', h, eq]
      · simp [H, G, band, h']
    linarith [pos i u hu, pos j v hv, neg i w hw, neg j z hz]
  refine (band_sum s H hh (fun i x hx => Classical.byContradiction fun h =>
    hx (indicator_of_notMem h _))).trans ?_
  change 2 * (∫ x, energy s H x) ≤ _
  change (∫ x, energy s F x) ≤ _ at he
  linarith [show 0 ≤ ∫ x, ‖𝓕⁻ f x‖ ^ 4 from integral_nonneg fun _ => by positivity]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_298470.main := by
  obtain ⟨hm, hp, hf, ht, hk⟩ := bands_spec
  refine ⟨bands, hm.nullMeasurableSet, hp, hf, ht, ⟨4, by norm_num, by norm_num, ?_⟩, hk⟩
  apply extend_four bands hm
  intro f h1 h2 h4
  exact band_limit f h1 h2 _ (fun s => finite_est s f ⟨h1, h2⟩ h4)
