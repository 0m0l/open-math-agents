import OMAStatements.S_mo_285605
import Mathlib

/-!
# Geometric divisor and local period characterization of basic hypergeometric germs

Source: https://mathoverflow.net/questions/285605
Credit: @Cameron-Lyons

The prescribed zero sequence and growth determine a normalizing entire
function. The period along xy = z pairs equal Fourier modes, including
when iterated. Thus one local comparison suffices for any finite lists
of parameters. Expansions and shift identities enter only in the proof
identifying the resulting germ.
-/

namespace OMA.S_mo_285605

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real NNReal ENNReal ComplexConjugate

noncomputable section

/-! ## Existence by a normally convergent product -/

section

variable {q : ℂ}

def canonical (q z : ℂ) := ∏' j : ℕ, (1-z*q^j)

lemma geom_sum (h : ‖q‖ < 1) (z : ℂ) : Summable (fun j : ℕ => ‖-(z*q^j)‖) := by
  simpa [norm_mul,norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg q) h).mul_left ‖z‖

lemma geom_prod (h : ‖q‖ < 1) (z : ℂ) :
    Multipliable (fun j : ℕ => 1-z*q^j) := by
  simpa only [sub_eq_add_neg] using
    multipliable_one_add_of_summable (f := fun j : ℕ => -(z*q^j)) (geom_sum h z)

lemma canon_ne (h : ‖q‖ < 1) {z : ℂ} (hz : ∀ j : ℕ, 1-z*q^j ≠ 0) :
    canonical q z ≠ 0 := by
  simp only [canonical,sub_eq_add_neg] at *
  exact tprod_one_add_ne_zero_of_summable (f := fun j : ℕ => -(z*q^j)) hz (geom_sum h z)

lemma regular (h : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    1 - z*q^j ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have ht : ‖z*q^j‖ < 1 := by
    rw [norm_mul,norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz (pow_le_one₀ (norm_nonneg _) h.le)
  rw [← he,norm_one] at ht
  exact lt_irrefl _ ht

lemma canon_differentiable (h : ‖q‖ < 1) : Differentiable ℂ (canonical q) := by
  intro z
  let R := ‖z‖ + 1
  have ho := isOpen_ball (x := (0 : ℂ)) (ε := R)
  have hs := (summable_geometric_of_lt_one (norm_nonneg q) h).mul_left R
  have hp := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun j (w : ℂ) => -(w*q^j)) ho hs
    (.of_forall fun j w hw => by
      rw [norm_neg,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (by simp [mem_ball] at hw; exact hw.le) (by positivity))
    (fun _ => by fun_prop)
  have hd : DifferentiableOn ℂ (canonical q) (ball 0 R) := by
    unfold canonical
    simp_rw [sub_eq_add_neg]
    refine hp.differentiableOn (.of_forall fun s => ?_) ho
    simpa [Finset.prod_fn] using
      (DifferentiableOn.finsetProd (𝕜 := ℂ) (s := ball 0 R) (u := s)
        (f := fun j (w : ℂ) => 1 + -(w*q^j)) (fun _ _ => by fun_prop))
  exact hd.differentiableAt (ho.mem_nhds (by simp [mem_ball,R]))

lemma fac_limit (h : ‖q‖ < 1) (z : ℂ) :
    Tendsto (fac q z) atTop (𝓝 (canonical q z)) :=
  (geom_prod h z).hasProd.tendsto_prod_nat

lemma split_prod (h : ‖q‖ < 1) (z : ℂ) (n : ℕ) :
    canonical q z = fac q z n * canonical q (z*q^n) := by
  have he : (fun i : ℕ => 1-z*q^(i+n)) = (fun i : ℕ => 1-z*q^n*q^i) := by
    funext i
    rw [pow_add]; ring
  have ht : Multipliable (fun i : ℕ => 1-z*q^(i+n)) := he.symm ▸ geom_prod h (z*q^n)
  have e := Multipliable.prod_mul_tprod_nat_mul' (f := fun i : ℕ => 1-z*q^i) (k := n) ht
  rw [he] at e
  exact e.symm

@[simp] lemma canon_zero (q : ℂ) : canonical q 0 = 1 := by simp [canonical]

lemma canon_step (h : ‖q‖ < 1) (z : ℂ) :
    canonical q z = (1-z) * canonical q (q*z) := by
  simpa [fac,mul_comm z q] using split_prod h z 1

end

/-! ## Growth on the circles through the divisor -/

section

variable {q : ℂ}

lemma fac_succ (q a : ℂ) (n : ℕ) :
    fac q a (n+1) = fac q a n * (1-a*q^n) := Finset.prod_range_succ _ _

lemma fac_head (q a : ℂ) (n : ℕ) :
    fac q a (n+1) = fac q (a*q) n * (1-a) := by
  unfold fac
  rw [Finset.prod_range_succ']
  simp only [pow_zero,mul_one,pow_succ',mul_assoc]

lemma growth_pos (h0 : q ≠ 0) (n : ℕ) : 0 < growth q n :=
  Finset.prod_pos fun j _ => pow_pos (inv_pos.mpr (norm_pos_iff.mpr h0)) (j+1)

lemma on_ring (h0 : q ≠ 0) (n : ℕ) {z : ℂ} (hz : ‖z‖ = ‖q‖⁻¹^n) :
    ‖z*q^n‖ = 1 := by
  rw [norm_mul,hz,norm_pow,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))]

lemma reflect_fac (h0 : q ≠ 0) (n : ℕ) (z : ℂ) (hz : ‖z‖ = ‖q‖⁻¹ ^ n) :
    ‖fac q z n‖ = growth q n * ‖fac q (q/(z*q^n)) n‖ := by
  induction n generalizing z with
  | zero => simp [growth,fac]
  | succ n ih =>
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ pow_ne_zero _ (inv_ne_zero
      (norm_ne_zero_iff.mpr h0)) : ‖z‖ ≠ 0)
    have he : ‖z*q‖ = ‖q‖⁻¹ ^ n := by
      rw [norm_mul,hz,pow_succ,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0),mul_one]
    have hi : ‖1-z‖ = ‖q‖⁻¹ ^ (n+1) * ‖1-q/(z*q^(n+1))*q^n‖ := by
      rw [← hz,← norm_mul,norm_sub_rev]
      congr 1
      rw [pow_succ]
      field_simp
    have hg : growth q (n+1) = growth q n * ‖q‖⁻¹^(n+1) := Finset.prod_range_succ _ _
    rw [fac_head,fac_succ,hg,norm_mul,ih _ he,hi,norm_mul,show z*q*q^n = z*q^(n+1) by
      rw [pow_succ',mul_assoc]]
    ring

lemma fac_avoid (h : ‖q‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) :
    fac q w n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => regular h hw j

lemma ring_fac_ne (h0 : q ≠ 0) (h : ‖q‖ < 1) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ = ‖q‖⁻¹ ^ n) : fac q z n ≠ 0 := by
  rw [← norm_ne_zero_iff,reflect_fac h0 n z hz]
  exact mul_ne_zero (growth_pos h0 _).ne' (norm_ne_zero_iff.mpr
    (fac_avoid h (by rwa [norm_div,on_ring h0 n hz,div_one]) n))

end

section

variable {q : ℂ}

lemma two_bounds (h : ‖q‖ < 1) :
    ∃ D : ℝ, 0 < D ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → ‖canonical q z‖ ≤ D) ∧
      ∀ z : ℂ, ‖z‖ ≤ ‖q‖ → ‖(canonical q z)⁻¹‖ ≤ D := by
  have hc := (canon_differentiable h).continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) ‖q‖).exists_bound_of_continuousOn
    (hc.continuousOn.inv₀ fun z hz => canon_ne h (regular h (lt_of_le_of_lt (by
      simpa [mem_closedBall] using hz) h)))
  refine ⟨max 1 (max C B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro z hz
    exact (hC z (by simpa [mem_closedBall])).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro z hz
    exact (hB z (by simpa [mem_closedBall])).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma bound_fac (h : ‖q‖ < 1) {D : ℝ} (hD : 0 < D)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖canonical q z‖ ≤ D)
    (hi : ∀ z : ℂ, ‖z‖ ≤ ‖q‖ → ‖(canonical q z)⁻¹‖ ≤ D)
    (w : ℂ) (hw : ‖w‖ ≤ ‖q‖) (n : ℕ) :
    ‖fac q w n‖ ≤ D*D ∧ 1 ≤ ‖fac q w n‖ * (D*D) := by
  have hw' : ‖w*q^n‖ ≤ ‖q‖ := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) h.le)).trans hw
  have hn := canon_ne h (regular h (hw'.trans_lt h))
  have hm := canon_ne h (regular h (hw.trans_lt h))
  have he := split_prod h w n
  constructor
  · have e : fac q w n = canonical q w * (canonical q (w*q^n))⁻¹ := by
      rw [he,mul_assoc,mul_inv_cancel₀ hn,mul_one]
    rw [e,norm_mul]
    exact mul_le_mul (hc _ (hw.trans h.le)) (hi _ hw') (norm_nonneg _) hD.le
  · calc
      1 = ‖fac q w n * canonical q (w*q^n) * (canonical q w)⁻¹‖ := by
        rw [← he,mul_inv_cancel₀ hm,norm_one]
      _ ≤ _ := by
        rw [mul_assoc,norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hc _ (hw'.trans h.le))
          (hi _ hw) (norm_nonneg _) hD.le) (norm_nonneg _)

end

/-! ## Removal of the prescribed zeros -/

section

variable {q : ℂ}

lemma canon_kernel (h0 : q ≠ 0) (h : ‖q‖ < 1) : kernel q (canonical q) := by
  obtain ⟨D,hD,hc,hi⟩ := two_bounds h
  refine ⟨canon_differentiable h,canon_zero q,?_,D*D*D,by positivity,?_⟩
  · intro n
    rw [split_prod h _ n,inv_mul_cancel₀ (pow_ne_zero _ h0),canon_step h 1]
    ring
  · intro n z hz
    have he := on_ring h0 n hz
    have hb := (bound_fac h hD hc hi (q/(z*q^n)) (by rw [norm_div,he,div_one]) n).1
    rw [split_prod h z n,norm_mul,reflect_fac h0 n z hz]
    calc
      _ ≤ growth q n * (D*D) * D := mul_le_mul
        (mul_le_mul_of_nonneg_left hb (growth_pos h0 n).le) (hc _ he.le)
        (norm_nonneg _) (by have := growth_pos h0 n; positivity)
      _ = _ := by ring

lemma lower_fac (h0 : q ≠ 0) (h : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ = ‖q‖⁻¹ ^ n →
      growth q n ≤ ‖fac q z n‖ * C := by
  obtain ⟨D,hD,hc,hi⟩ := two_bounds h
  refine ⟨D*D,by positivity,fun n z hz => ?_⟩
  have he := on_ring h0 n hz
  have hb := (bound_fac h hD hc hi (q/(z*q^n)) (by rw [norm_div,he,div_one]) n).2
  rw [reflect_fac h0 n z hz,mul_assoc]
  exact le_mul_of_one_le_right (growth_pos h0 n).le hb

lemma divide_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} (ha : F a = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (z-a) * G z := by
  refine ⟨dslope F a, differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn),fun z => ?_⟩
  simpa only [smul_eq_mul,ha,sub_zero] using (sub_smul_dslope F a z).symm

lemma divide_all (h0 : q ≠ 0) (h : ‖q‖ < 1) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hZ : F 0 = 0) (hr : ∀ n : ℕ, F ((q^n)⁻¹) = 0) (n : ℕ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = z * fac q z n * G z := by
  induction n with
  | zero =>
    obtain ⟨G,hd,hg⟩ := divide_zero hF hZ
    exact ⟨G,hd,fun z => by simpa [fac] using hg z⟩
  | succ n ih =>
    obtain ⟨G,hd,hg⟩ := ih
    have hn := pow_ne_zero n h0
    have hf := ring_fac_ne h0 h n (z := (q^n)⁻¹) (by rw [norm_inv,norm_pow,inv_pow])
    have hz := hr n
    rw [hg] at hz
    obtain ⟨U,hu,he⟩ := divide_zero hd ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (inv_ne_zero hn) hf))
    refine ⟨fun z => U z / (-q^n),hu.div_const _,fun z => ?_⟩
    rw [hg,he,fac_succ]
    field_simp
    ring

end

/-! ## Uniqueness by the maximum modulus principle -/

section

variable {q : ℂ}

lemma kernel_unique (h0 : q ≠ 0) (h : ‖q‖ < 1) {E E' : ℂ → ℂ}
    (he : kernel q E) (he' : kernel q E') : E = E' := by
  obtain ⟨de,ze,re,M,hM,bM⟩ := he
  obtain ⟨de',ze',re',N,hN,bN⟩ := he'
  obtain ⟨C,hC,bC⟩ := lower_fac h0 h
  have hq := norm_pos_iff.mpr h0
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hq).mpr h)
  let F := fun w => E w - E' w
  have df : Differentiable ℂ F := de.sub de'
  have zf : F 0 = 0 := by simp [F,ze,ze']
  have rf : ∀ n : ℕ, F ((q^n)⁻¹) = 0 := fun n => by simp [F,re,re']
  funext z
  apply sub_eq_zero.mp
  change F z = 0
  apply norm_le_zero_iff.mp
  have lim := ((fac_limit h z).norm.const_mul ‖z‖).mul
    (ht.const_div_atTop ((M+N)*C))
  rw [mul_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [ht.eventually (eventually_gt_atTop ‖z‖)] with n hn
  obtain ⟨G,hd,hg⟩ := divide_all h0 h df zf rf n
  have bound (w : ℂ) (hw : w ∈ frontier (ball (0:ℂ) (‖q‖⁻¹^n))) :
      ‖G w‖ ≤ (M+N)*C / ‖q‖⁻¹^n := by
    have he : ‖w‖ = ‖q‖⁻¹^n := by
      simpa [mem_sphere] using frontier_ball_subset_sphere hw
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (ring_fac_ne h0 h n he))
    calc
      _ = ‖F w‖ := by rw [hg,norm_mul,norm_mul,he]; ring
      _ ≤ ‖E w‖ + ‖E' w‖ := norm_sub_le _ _
      _ ≤ M * growth q n + N * growth q n := add_le_add (bM n w he) (bN n w he)
      _ = (M+N) * growth q n := by ring
      _ ≤ (M+N) * (‖fac q w n‖ * C) := by gcongr; exact bC n w he
      _ = _ := by ring
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hd.diffContOnCl bound (z := z) (subset_closure (by simpa [mem_ball] using hn))
  rw [hg,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end

/-! ## Full-circle orthogonality -/

def circle := Icc (0:ℝ) (2*π)
def tau : ℂ := ((2*π:ℝ):ℂ)

lemma tau_ne : tau ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

@[simp] lemma rot_zero : rot 0 = 1 := by simp [rot]
@[simp] lemma rot_turn : rot (2*π) = 1 := by simp [rot,Complex.exp_two_pi_mul_I]
@[simp] lemma norm_rot (s : ℝ) : ‖rot s‖ = 1 := by simp [rot,Complex.norm_exp]
@[simp] lemma rot_neg (s : ℝ) : rot (-s) = (rot s)⁻¹ := by simp [rot,Complex.exp_neg]
lemma rot_cont : Continuous rot := by unfold rot; fun_prop

def phase (r j : ℕ) (s : ℝ) := rot s ^ r * rot (-s) ^ j

lemma phase_cont (r j : ℕ) : Continuous (phase r j) :=
  (rot_cont.pow r).mul ((rot_cont.comp continuous_neg).pow j)

lemma phase_exp (r j : ℕ) (s : ℝ) :
    phase r j s = Complex.exp ((s:ℂ) * (((r:ℂ)-j)*Complex.I)) := by
  unfold phase rot
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast; congr 1; ring

lemma phase_deriv (r j : ℕ) (s : ℝ) :
    HasDerivAt (phase r j) (phase r j s * (((r:ℂ)-j)*Complex.I)) s := by
  have h := ((hasDerivAt_id' (s:ℂ)).comp_ofReal.mul_const (((r:ℂ)-j)*Complex.I)).cexp
  simp only [one_mul] at h
  simp_rw [funext (phase_exp r j)]
  exact h

lemma phase_integral (r j : ℕ) :
    (∫ t in circle, phase r j t) = if r = j then tau else 0 := by
  have hp : 0 ≤ 2 * π := by positivity
  by_cases h : r = j
  · subst j
    simp only [phase_exp, sub_self, zero_mul, mul_zero, Complex.exp_zero, if_true]
    rw [setIntegral_const,Complex.real_smul,circle,Real.volume_real_Icc,sub_zero,
      max_eq_left hp,mul_one]
    rfl
  rw [if_neg h]
  let c := ((r:ℂ)-j)*Complex.I
  have hn : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
  have hd (s : ℝ) : HasDerivAt (fun t => phase r j t / c) (phase r j s) s := by
    simpa only [c,mul_div_cancel_right₀ _ hn] using (phase_deriv r j s).div_const c
  rw [circle,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((phase_cont r j).intervalIntegrable _ _)]
  simp [phase]

lemma exchange {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hc : ∀ j, Continuous (F j)) (hb : ∀ j, ∀ s ∈ circle, ‖F j s‖ ≤ u j)
    (hs : ∀ s, HasSum (fun j => F j s) (f s)) :
    HasSum (fun j => ∫ s in circle, F j s) (∫ s in circle, f s) := by
  apply hasSum_integral_of_dominated_convergence (fun j _ => u j)
  · exact fun j => (hc j).aestronglyMeasurable
  · intro j
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := 2*π))]
      with s hs using hb j s hs
  · exact Eventually.of_forall fun _ => hu
  · unfold circle; exact integrable_const _
  · exact Eventually.of_forall hs

/-! ## Coefficient extraction on arbitrarily small circles -/

section

def Expands (f : ℂ → ℂ) (a : ℕ → ℂ) :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => a n * z^n) (f z)

def OnCircle (f : ℂ → ℂ) (a : ℕ → ℂ) (x : ℂ) :=
  ∀ t : ℝ, HasSum (fun n => a n * x^n * rot t^n) (f (x * rot t))

variable {f g : ℂ → ℂ} {a b : ℕ → ℂ} {x y : ℂ}

lemma Expands.circles (h : Expands f a) : ∀ᶠ x in 𝓝 (0 : ℂ), OnCircle f a x := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine Metric.eventually_nhds_iff.mpr ⟨r,hr,fun z hz t => ?_⟩
  have hs := hb (y := z * rot t) (by simpa [norm_mul] using hz)
  simpa only [mul_pow,mul_assoc] using hs

lemma OnCircle.abs_sum (h : OnCircle f a x) : Summable (fun n => ‖a n * x^n‖) := by
  apply summable_norm_iff.mpr
  simpa using (h 0).summable

lemma OnCircle.cont (h : OnCircle f a x) : Continuous (fun t => f (x * rot t)) := by
  have he : (fun t => f (x * rot t)) =
      (fun t => ∑' n, a n * x^n * rot t^n) := funext fun t => (h t).tsum_eq.symm
  rw [he]
  exact continuous_tsum (f := fun n t => a n * x^n * rot t^n)
    (fun n => continuous_const.mul (rot_cont.pow n)) h.abs_sum
    (fun _ _ => by simp [norm_pow])

lemma OnCircle.extract (h : OnCircle f a x) (j : ℕ) :
    (∫ t in circle, f (x * rot t) * rot (-t)^j) = a j * x^j * tau := by
  have hi := exchange (F := fun n t => a n * x^n * phase n j t)
    (f := fun t => f (x * rot t) * rot (-t)^j) h.abs_sum
    (fun n => continuous_const.mul (phase_cont n j))
    (fun _ _ _ => by simp [phase,norm_pow])
    (fun t => ((h t).mul_right (rot (-t)^j)).congr_fun fun n => by simp only [phase,mul_assoc])
  apply hi.unique
  apply (hasSum_ite_eq j (a j * x^j * tau)).congr_fun
  intro n
  rw [integral_const_mul,phase_integral]
  split <;> simp_all only [mul_zero]

lemma Expands.unique (hf : Expands f a) (hg : Expands f b) : a = b := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hf.circles.and hg.circles)
  let z : ℂ := ((r/2 : ℝ) : ℂ)
  have hn : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  obtain ⟨h1,h2⟩ := hb (y := z) (by
    rw [dist_zero_right,Complex.norm_of_nonneg (by positivity : 0 ≤ r/2)]; linarith)
  funext j
  exact mul_right_cancel₀ (pow_ne_zero j hn) (mul_right_cancel₀ tau_ne
    ((h1.extract j).symm.trans (h2.extract j)))

lemma Expands.eq_iff (hf : Expands f a) (hg : Expands g b) :
    (f =ᶠ[𝓝 0] g) ↔ a = b := by
  constructor
  · intro he
    apply hf.unique
    filter_upwards [hg,he] with z h hz
    rwa [hz]
  · rintro rfl
    filter_upwards [hf,hg] with _ h₁ h₂ using h₁.unique h₂

end

/-! ## The local period pairs equal modes -/

section

variable {f g : ℂ → ℂ} {a b : ℕ → ℂ} {x y : ℂ}

lemma diagonal (hf : OnCircle f a x) (hg : OnCircle g b y) :
    HasSum (fun n => a n * b n * (x*y)^n)
      (tau⁻¹ * ∫ t in circle, f (x * rot t) * g (y * rot (-t))) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := circle) hf.cont.continuousOn
  have hi := exchange (F := fun n t => f (x * rot t) * (b n * y^n * rot (-t)^n))
    (f := fun t => f (x * rot t) * g (y * rot (-t))) (hg.abs_sum.mul_left D)
    (fun n => hf.cont.mul (continuous_const.mul ((rot_cont.comp continuous_neg).pow n)))
    (fun n t ht => by
      rw [norm_mul,norm_mul (b n * y^n),norm_pow,norm_rot,one_pow,mul_one]
      exact mul_le_mul_of_nonneg_right (hD t ht) (norm_nonneg _))
    (fun t => (hg (-t)).mul_left _)
  apply (hi.mul_left tau⁻¹).congr_fun
  intro n
  have he (t : ℝ) : f (x * rot t) * (b n * y^n * rot (-t)^n) =
      b n * y^n * (f (x * rot t) * rot (-t)^n) := by ring
  simp_rw [he]
  rw [integral_const_mul,hf.extract,mul_pow]
  have := tau_ne
  field_simp

def rad (z : ℂ) : ℂ := Real.sqrt ‖z‖

lemma rad_mul (z : ℂ) : rad z * (z / rad z) = z := by
  by_cases h : z = 0
  · simp [h]
  · have hp := norm_pos_iff.mpr h
    have hn : rad z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    field_simp

lemma rad_norm (z : ℂ) : ‖rad z‖ = Real.sqrt ‖z‖ :=
  Complex.norm_of_nonneg (Real.sqrt_nonneg _)

lemma other_norm (z : ℂ) : ‖z / rad z‖ = Real.sqrt ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  have hp := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  rw [norm_div,rad_norm,div_eq_iff hp.ne',← sq,Real.sq_sqrt (norm_nonneg _)]

lemma Expands.period (hf : Expands f a) (hg : Expands g b) :
    Expands (period f g) (fun n => a n * b n) := by
  have ht : Tendsto (fun z : ℂ => Real.sqrt ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.sqrt.tendsto (0:ℂ))
  have h1 : Tendsto rad (𝓝 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [rad_norm] using ht)
  have h2 : Tendsto (fun z => z / rad z) (𝓝 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [other_norm]
    exact ht
  filter_upwards [h1.eventually hf.circles,h2.eventually hg.circles] with z ha hb
  have H := diagonal ha hb
  rw [rad_mul] at H
  exact H

end

/-! ## Identification of the kernel and quotient germs -/

section

variable {f g : ℂ → ℂ} {a b : ℕ → ℂ} {q : ℂ}

lemma has_expansion (hf : AnalyticAt ℂ f 0) : ∃ a, Expands f a := by
  obtain ⟨r,hr,hb⟩ := hf.exists_ball_analyticOnNhd
  refine ⟨fun n => (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  apply (Complex.hasSum_taylorSeries_on_ball hb.differentiableOn hz).congr_fun
  intro j
  rw [sub_zero,smul_eq_mul,smul_eq_mul]; ring

lemma Expands.zero (hf : Expands f a) : a 0 = f 0 := by
  have hs := hf.self_of_nhds
  have h : HasSum (fun n => a n * (0:ℂ)^n) (a 0) := by
    simpa only [pow_zero,mul_one] using
      (hasSum_single (f := fun n => a n * (0:ℂ)^n) 0
        (fun n hn => by simp [zero_pow hn]))
  exact h.unique hs

lemma Expands.rescale (hf : Expands f a) (q : ℂ) :
    Expands (fun z => f (q*z)) (fun n => a n * q^n) := by
  have ht : Tendsto (fun z => q*z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => q*z) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually hf] with z hz
  simpa only [mul_pow,mul_assoc] using hz

def shiftBy (u : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => u * a n

lemma Expands.linear (hf : Expands f a) (u : ℂ) :
    Expands (fun z => (1-u*z) * f z) (fun n => a n - shiftBy u a n) := by
  filter_upwards [hf] with z hz
  have ht : HasSum (fun n => shiftBy u a n * z^n) (u*z*f z) := by
    have hs : HasSum (fun n => shiftBy u a (n+1) * z^(n+1)) (u*z*f z) :=
      (hz.mul_left (u*z)).congr_fun fun n => by rw [shiftBy,pow_succ]; ring
    simpa [shiftBy] using
      (HasSum.zero_add (f := fun n => shiftBy u a n * z^n) hs)
  rw [sub_mul,one_mul]
  exact (hz.sub ht).congr_fun fun n => sub_mul _ _ _

lemma recursion (hf : Expands f a) {u v : ℂ}
    (he : ∀ᶠ z in 𝓝 (0:ℂ), (1-u*z)*f z = (1-v*z)*f (q*z)) (n : ℕ) :
    a (n+1) * (1-q*q^n) = a n * (u-v*q^n) := by
  have H := ((hf.linear u).eq_iff ((hf.rescale q).linear v)).mp he
  have K := congrFun H (n+1)
  simp only [shiftBy,pow_succ] at K
  linear_combination K

end

section

variable {q : ℂ}

lemma identify (h : ‖q‖ < 1) {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    {u v : ℂ} (he : ∀ᶠ z in 𝓝 (0:ℂ), (1-u*z)*f z = (1-v*z)*f (q*z))
    (p : ℕ → ℂ) (hp : p 0 = 1) (hs : ∀ n, p (n+1) = p n * (u-v*q^n)) :
    Expands f (fun n => p n / fac q q n) := by
  obtain ⟨a,hf⟩ := has_expansion ha
  have e (n : ℕ) : p n = a n * fac q q n := by
    induction n with
    | zero => simp [hp,hf.zero,h0,fac]
    | succ n ih =>
      rw [hs,ih,fac_succ]
      linear_combination -fac q q n * recursion hf he n
  have ea : a = (fun n => p n / fac q q n) := funext fun n =>
    (eq_div_iff (fac_avoid h h n)).mpr (e n).symm
  rwa [← ea]

lemma expand_E (h : ‖q‖ < 1) : Expands (canonical q) (fun n => weight q n / fac q q n) := by
  refine identify h ((canon_differentiable h).analyticAt 0) (canon_zero q)
    (u := 0) (v := 1) (.of_forall fun z => ?_) _ (by simp [weight]) (fun n => ?_)
  · simpa only [zero_mul,sub_zero,one_mul] using canon_step h z
  · simp [weight,Finset.prod_range_succ]

lemma expand_H (h : ‖q‖ < 1) (a : ℂ) :
    Expands (sectionAt (canonical q) a) (fun n => fac q a n / fac q q n) := by
  have hd := canon_differentiable h
  have ha : AnalyticAt ℂ (sectionAt (canonical q) a) 0 :=
    ((hd.comp (show Differentiable ℂ (fun z => a*z) by fun_prop)).analyticAt 0).div (hd.analyticAt 0) (by simp)
  refine identify h ha (by simp [sectionAt]) (u := 1) (v := a) ?_
    (fac q a) (by simp [fac]) (fac_succ q a)
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  have hn : 1-z ≠ 0 := by simpa using regular h (z := z) (by simpa [mem_ball] using hz) 0
  simp only [sectionAt,one_mul]
  rw [canon_step h (a*z),canon_step h z,show q*(a*z) = a*(q*z) by ring]
  rw [← div_div,← mul_div_assoc,mul_div_cancel₀ _ hn,mul_div_assoc]

lemma expand_unit : Expands (fun z => (1-z)⁻¹) (fun _ => 1) := by
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  simpa using hasSum_geometric_of_norm_lt_one (ξ := z) (by simpa [mem_ball] using hz)

end

/-! ## Combining the parameter lists -/

section

variable {q : ℂ} {f : ℂ → ℂ} {a : ℕ → ℂ}

lemma expand_rep (h : ‖q‖ < 1) (hf : Expands f a) (k : ℕ) :
    Expands (foldPeriod (List.replicate k (canonical q)) f)
      (fun n => (weight q n / fac q q n)^k * a n) := by
  induction k with
  | zero => simpa [foldPeriod] using hf
  | succ k ih =>
    rw [List.replicate_succ,foldPeriod]
    simpa only [pow_succ',mul_assoc] using (expand_E h).period ih

lemma expand_fold (h : ‖q‖ < 1) (hf : Expands f a) (L : List ℂ) (k : ℕ) :
    Expands (foldPeriod (L.map (sectionAt (canonical q)) ++ List.replicate k (canonical q)) f)
      (fun n => (params q L n * weight q n ^ k) /
        (fac q q n) ^ (L.length + k) * a n) := by
  induction L with
  | nil =>
    simpa [params,div_pow] using expand_rep h hf k
  | cons u L ih =>
    simp only [List.map_cons,List.cons_append,foldPeriod,List.length_cons]
    have H := (expand_H h u).period ih
    convert H using 2
    rename_i n
    simp only [params,List.map_cons,List.prod_cons]
    rw [show L.length + 1 + k = L.length + k + 1 by omega,pow_succ]
    simp only [div_eq_mul_inv,mul_inv]
    ring

lemma params_ne {L : List ℂ} (hl : ∀ b ∈ L, ∀ j : ℕ, 1-b*q^j ≠ 0)
    (n : ℕ) : params q L n ≠ 0 := by
  induction L with
  | nil => simp [params]
  | cons b L ih =>
    have hm : fac q b n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hl b (by simp) j
    simpa [params] using mul_ne_zero hm (ih fun x hx => hl x (by simp [hx]))

lemma weight_ne (h0 : q ≠ 0) (n : ℕ) : weight q n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (pow_ne_zero j h0)

end

section

variable {q : ℂ} {A B : List ℂ} {f : ℂ → ℂ} {a : ℕ → ℂ}

lemma cancel_factor {X Y W D u : ℂ} (hY : Y ≠ 0) (hW : W ≠ 0) (hD : D ≠ 0)
    (r s : ℕ) :
    Y * W^r / D^s * u = X / D^(s+1) ↔ u = X / (Y*D) / W^r := by
  have hn : Y * W^r / D^s ≠ 0 := by positivity
  have he : Y * W^r / D^s * (X / (Y*D) / W^r) = X / D^(s+1) := by
    rw [pow_succ]
    field_simp
  rw [← he,mul_right_inj' hn]

lemma balance (h0 : q ≠ 0) (h : ‖q‖ < 1) (hb : ∀ b ∈ B, ∀ j : ℕ, 1-b*q^j ≠ 0)
    (n : ℕ) :
    params q B n * weight q n ^ (A.length - (B.length + 1)) /
        fac q q n ^ (B.length + (A.length - (B.length + 1))) * a n =
      params q A n * weight q n ^ (B.length + 1 - A.length) /
        fac q q n ^ (A.length + (B.length + 1 - A.length)) * 1 ↔
      a n = coeff q A B n := by
  rw [mul_one,show A.length + (B.length + 1 - A.length) =
    B.length + (A.length - (B.length + 1)) + 1 by omega,
    cancel_factor (params_ne hb n) (weight_ne h0 n) (fac_avoid h h n)]
  unfold coeff
  rw [mul_div_right_comm]

lemma test_iff (h0 : q ≠ 0) (h : ‖q‖ < 1) (hb : ∀ b ∈ B, ∀ j : ℕ, 1-b*q^j ≠ 0)
    (hf : Expands f a) :
    periodTest (canonical q) A B f ↔ Expands f (coeff q A B) := by
  have e : periodTest (canonical q) A B f ↔ a = coeff q A B := by
    unfold periodTest
    rw [(expand_fold h hf B _).eq_iff (expand_fold h expand_unit A _),
      funext_iff,funext_iff (f := a)]
    exact forall_congr' fun n => balance h0 h hb n
  rw [e]
  exact ⟨fun ha => ha ▸ hf, fun hc => hf.unique hc⟩

end

/-! ## Existence on the disk, including terminating series -/

section

variable {q : ℂ} {A B : List ℂ}

def limitParams (q : ℂ) (A : List ℂ) : ℂ := (A.map (canonical q)).prod

lemma params_limit (h : ‖q‖ < 1) (A : List ℂ) :
    Tendsto (params q A) atTop (𝓝 (limitParams q A)) := by
  induction A with
  | nil =>
    have e : params q [] = (fun _ => 1) := by ext; simp [params]
    rw [e,show limitParams q [] = 1 by simp [limitParams]]
    exact tendsto_const_nhds
  | cons a A ih =>
    have e : params q (a::A) = (fun n => fac q a n * params q A n) := by
      funext n; simp [params]
    rw [e,show limitParams q (a::A) = canonical q a * limitParams q A by simp [limitParams]]
    exact (fac_limit h a).mul ih

lemma params_limit_ne (h : ‖q‖ < 1) (hb : ∀ b ∈ B, ∀ j : ℕ, 1-b*q^j ≠ 0) :
    limitParams q B ≠ 0 := by
  simp only [limitParams,ne_eq,List.prod_eq_zero_iff,List.mem_map]
  rintro ⟨a,ha,hz⟩
  exact canon_ne h (hb a ha) hz

lemma weight_bound (h : ‖q‖ < 1) (n : ℕ) : ‖weight q n‖ ≤ 1 := by
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_one (fun i _ => norm_nonneg _) ?_)
  intro i _
  rw [norm_neg,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h.le

lemma coeff_bound (h : ‖q‖ < 1) (hb : ∀ b ∈ B, ∀ j : ℕ, 1-b*q^j ≠ 0)
    (hAB : A.length ≤ B.length+1 ∨ ∃ a ∈ A, ∃ j : ℕ, 1-a*q^j = 0) :
    ∃ C : ℝ, ∀ n, ‖coeff q A B n‖ ≤ C := by
  rcases hAB with hAB | ⟨a,ha,j,hj⟩
  · have ht := (params_limit h A).div ((params_limit h B).mul (fac_limit h q))
      (mul_ne_zero (params_limit_ne h hb) (canon_ne h (regular h h)))
    obtain ⟨C,hC⟩ := ht.norm.bddAbove_range
    refine ⟨C,fun n => ?_⟩
    rw [coeff,Nat.sub_eq_zero_of_le hAB,pow_zero,div_one,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (weight_bound h n))).trans (hC (mem_range_self n))
  · have ht : Tendsto (coeff q A B) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop j] with n hn
      have he : fac q a n = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr hn) hj
      have hp : params q A n = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨a,ha,he⟩)
      simp [coeff,hp]
    obtain ⟨C,hC⟩ := ht.norm.bddAbove_range
    exact ⟨C,fun n => hC (mem_range_self n)⟩

end

lemma bounded_series {a : ℕ → ℂ} {C : ℝ} (hc : ∀ n, ‖a n‖ ≤ C) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z^n) (F z) := by
  refine ⟨fun z => ∑' n, a n * z^n,?_,?_⟩
  · intro z hz
    have h : ‖z‖ < 1 := by simpa [mem_ball] using hz
    obtain ⟨r,hr,hr'⟩ := exists_between h
    have hr₀ := (norm_nonneg z).trans hr.le
    have hC := (norm_nonneg (a 0)).trans (hc 0)
    have hd := Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n (w : ℂ) => a n * w^n) (U := ball (0:ℂ) r)
      ((summable_geometric_of_lt_one hr₀ hr').mul_left C)
      (fun n => by fun_prop) isOpen_ball (fun n w hw => by
        rw [norm_mul,norm_pow]
        have hw' : ‖w‖ ≤ r := by simp [mem_ball] at hw; exact hw.le
        exact mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg _) hw' n)
          (by positivity) hC)
    exact (hd.differentiableAt (isOpen_ball.mem_nhds (by simpa [mem_ball]
      using hr))).differentiableWithinAt
  · intro z hz
    apply Summable.hasSum
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C)
      (fun n => by
        rw [norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity))

end

end OMA.S_mo_285605

open OMA.S_mo_285605 Filter Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_285605.main := by
  intro q h0 h
  have hk := canon_kernel h0 h
  refine ⟨⟨canonical q,hk,fun E hE => kernel_unique h0 h hE hk⟩,?_⟩
  intro E hE A B hb
  rw [kernel_unique h0 h hE hk]
  constructor
  · intro F hF
    obtain ⟨a,ha⟩ := has_expansion hF
    exact test_iff h0 h hb ha
  · intro hAB
    obtain ⟨C,hC⟩ := coeff_bound h hb hAB
    obtain ⟨F,hF,hs⟩ := bounded_series hC
    have hf : Expands F (coeff q A B) := by
      filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
      exact hs z (by simpa [mem_ball] using hz)
    exact ⟨F,hF,(test_iff h0 h hb hf).mpr hf,hs⟩
