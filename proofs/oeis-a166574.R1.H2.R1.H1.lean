import OMAReductions.R_oeis_a166574_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A166574: the paired theta increments on a dyadic interval.
-- The analytic argument through htend and the comparison of psi and theta
-- are adapted from my earlier proof, open-math-agents PR #352320.
-- The dyadic transfer and the summable odd correction are specific to this step.

/-
First construct a nonnegative integrable kernel with compact frequency
support as the Fourier transform of a convolution of smooth bumps.
The Laplace transform of exp(-t) psi(exp t) - 1 on the positive half-line
has a continuous extension to the imaginary axis, using Mathlib's
Dirichlet series for the residue class modulo one.

For every fixed width, damp the translated average, swap integrals,
and remove the damping by dominated convergence on both sides. The
Riemann-Lebesgue lemma now makes these averages tend to zero.
Monotonicity of psi rules out any fixed excursion above or below 1
for the normalized function, giving the prime number theorem.

Then remove prime powers to obtain the theta version.
-/
namespace PrimePosition
open MeasureTheory Filter Set FourierTransform
open scoped Topology Real Classical FourierTransform
noncomputable section

open scoped ComplexConjugate

lemma kernel :
    ∃ (φ : ℝ → ℂ) (K : ℝ → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
      Continuous K ∧ Integrable K ∧ (∀ y, 0 ≤ K y) ∧ 0 < ∫ y, K y ∧
      ∀ y : ℝ, 𝓕 φ y = (K y : ℂ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g : ℝ → ℂ := fun x => (b x:ℂ)
  have cs : HasCompactSupport g := b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)
  have cd : ContDiff ℝ (↑(⊤:ℕ∞)) g := by
    exact Complex.ofRealCLM.contDiff.comp b.contDiff
  let G := cs.toSchwartzMap cd
  let W : ℝ → ℂ := 𝓕 g
  have wi : Integrable W := (𝓕 G).integrable
  have wc : Continuous W := (𝓕 G).continuous
  have gi : Integrable g := G.integrable
  let φ := convolution g g (ContinuousLinearMap.mul ℂ ℂ) volume
  let K (x : ℝ) := ‖W x‖ ^ 2
  have kc : Continuous K := wc.norm.pow 2
  have r (x : ℝ) : conj (W x) = W x := by
    unfold W
    rw [Real.fourier_real_eq_integral_exp_smul,← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self _ volume]
    apply integral_congr_ae
    filter_upwards with t
    simp [g,b.neg,smul_eq_mul,← Complex.exp_conj]
    left
    congr 1
    norm_num
    ring
    left; left;rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  have e (y : ℝ) : 𝓕 φ y = (K y : ℂ) := by
    rw [show 𝓕 φ y = W y * W y from Real.fourier_mul_convolution_eq gi gi y]
    rw [show (K y:ℂ) = W y * conj (W y) by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq],r]
  have wz : W 0 = ↑(∫ t, b t) := by
    simp [W,Real.fourier_real_eq_integral_exp_smul,g,integral_complex_ofReal]
  have kz : 0 < K 0 := by
    have p := b.integral_pos (μ:=volume)
    unfold K
    rw [wz,Complex.norm_real,Real.norm_eq_abs]
    positivity
  have ki : Integrable K := by
    apply (wi.norm.const_mul (∫ x, ‖g x‖)).mono' kc.aestronglyMeasurable
    filter_upwards with y
    have l : ‖W y‖ ≤ ∫ x, ‖g x‖ := by
      unfold W
      rw [Real.fourier_real_eq_integral_exp_smul]
      apply (norm_integral_le_integral_norm _).trans
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards with t
      rw [norm_smul,Complex.norm_exp]
      simp
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖W y‖),sq]
    exact mul_le_mul_of_nonneg_right l (norm_nonneg _)
  refine ⟨φ,K,cs.continuous_convolution_right _ gi.locallyIntegrable cd.continuous,
    cs.convolution _ cs,kc,ki,(fun _ => sq_nonneg _),?_,e⟩
  exact integral_pos_of_integrable_nonneg_nonzero kc ki (fun _ => sq_nonneg _) kz.ne'

open ArithmeticFunction Chebyshev Asymptotics

def h (x : ℝ) : ℝ := psi (Real.exp x) / Real.exp x
def f (x : ℝ) : ℝ := if 0 < x then h x - 1 else 0

lemma hm : Measurable h :=
  (psi_mono.measurable.comp Real.measurable_exp).div Real.measurable_exp

lemma fm : Measurable f := by
  exact Measurable.ite measurableSet_Ioi (hm.sub measurable_const) measurable_const

lemma hb (x : ℝ) : 0 ≤ h x ∧ h x ≤ Real.log 4 + 4 := by
  exact ⟨div_nonneg (psi_nonneg _) (Real.exp_pos x).le,
    (div_le_iff₀ (Real.exp_pos _)).mpr (psi_le_const_mul_self (Real.exp_pos _).le)⟩

lemma fb (x : ℝ) : |f x| ≤ Real.log 4 + 5 := by
  have e := hb x
  unfold f
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma psi_icc (x : ℝ) : psi x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt k := by
  have e : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext; simp;omega
  rw [Chebyshev.psi,e]

lemma lap_psi (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (vonMangoldt n:ℂ)) s =
      s * ∫ x in Ioi (0:ℝ), (psi (Real.exp x):ℂ) * Complex.exp (-s*x) := by
  have a : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, vonMangoldt k)
      =O[atTop] (fun n : ℕ => (n:ℝ) ^ (1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (Real.log 4 + 4)
    filter_upwards with n
    have e := psi_icc (n:ℝ)
    rw [Nat.floor_natCast] at e
    rw [← e,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (psi_nonneg _),abs_of_nonneg (Nat.cast_nonneg n)]
    exact psi_le_const_mul_self (Nat.cast_nonneg _)
  rw [LSeries_eq_mul_integral_of_nonneg _ (by norm_num) hs a (fun _ => vonMangoldt_nonneg)]
  congr 1
  have im : Real.exp '' Ioi 0 = Ioi 1 := by simp [Real.image_exp_Ioi]
  rw [← im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_strictMono.injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [abs_of_pos (Real.exp_pos x),Complex.real_smul,psi_icc,Complex.ofReal_sum]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne' :
    (Real.exp x:ℂ) ≠ 0), ← Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp]
  rw [Complex.ofReal_exp,mul_left_comm,← Complex.exp_add]
  congr 2
  ring

def F (s : ℂ) := (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (1+s) - 1) / (1+s)
def damp (s : ℂ) (x : ℝ) := Complex.exp (-s*x) * f x

lemma FC : ContinuousOn F {z : ℂ | 0 ≤ z.re} := by
  refine ContinuousOn.div ?_ (by fun_prop) ?_
  · apply ContinuousOn.sub _ continuousOn_const
    exact (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp
      (f:=fun z : ℂ => 1+z) (by fun_prop) (by intro z hz;simpa using hz)
  · intro s hs
    change 0 ≤ s.re at hs
    exact ne_of_apply_ne Complex.re (by simp;linarith)

lemma auxF (s : ℂ) (hs : 0 < s.re) :
    F s = LSeries (fun n => (vonMangoldt n:ℂ)) (1+s) / (1+s) - 1/s := by
  have z : s ≠ 0 := ne_of_apply_ne Complex.re hs.ne'
  have w : 1+s ≠ 0 := ne_of_apply_ne Complex.re (by simp;linarith)
  have e : vonMangoldt.residueClass (1:ZMod 1) = fun n => vonMangoldt n := by
    ext n
    exact indicator_of_mem (show n ∈ {m : ℕ | (m:ZMod 1) = 1} from Subsingleton.elim _ _) _
  have b := vonMangoldt.eqOn_LFunctionResidueClassAux (a:=(1:ZMod 1)) isUnit_one
    (show 1+s ∈ {s : ℂ | 1 < s.re} by simp [hs])
  unfold F
  rw [b,e]
  simp only [Nat.totient_one,Nat.cast_one,inv_one,add_sub_cancel_left]
  field_simp
  ring

lemma dn (s : ℂ) (hs : 0 ≤ s.re) (x : ℝ) : ‖damp s x‖ ≤ Real.log 4+5 := by
  by_cases h : 0 < x
  · rw [damp,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (fb x)
    rw [Real.exp_le_one_iff]
    simp [mul_nonneg hs h.le]
  simp [damp,f,h]
  positivity

lemma di (s : ℂ) (hs : 0 < s.re) : Integrable (damp s) := by
  have b := (integrableOn_exp_mul_complex_Ioi (a:=-s) (by simpa using hs) 0).integrable_indicator
    measurableSet_Ioi
  apply (b.norm.mul_const (Real.log 4+5)).mono' (by unfold damp;have := fm;fun_prop)
  filter_upwards with x
  rw [damp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases e : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr e)]
    exact mul_le_mul_of_nonneg_left (fb x) (norm_nonneg _)
  simp [f,e]

lemma lap (s : ℂ) (hs : 0 < s.re) : (∫ x, damp s x) = F s := by
  have w : 1+s ≠ 0 := ne_of_apply_ne Complex.re (by simp;linarith)
  have a := integrableOn_exp_mul_complex_Ioi (a:=-s) (by simpa using hs) 0
  have z : (∫ x, damp s x) = ∫ x in Ioi (0:ℝ), damp s x := by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall (fun x => by
      by_cases e : 0 < x <;> simp [damp,f,e]))
  rw [z,auxF s hs,lap_psi _ (by simp [hs]),mul_div_cancel_left₀ _ w]
  apply eq_sub_iff_add_eq.mpr
  have va : (∫ x in Ioi (0:ℝ), Complex.exp (-s*x)) = 1/s := by
    rw [integral_exp_mul_complex_Ioi (by simpa using hs)]
    simp
  rw [← va,← integral_add (di s hs).integrableOn a]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have e : 0 < t := ht
  simp only [damp,f,if_pos e,h,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_exp]
  rw [show -(1+s)*(t:ℂ) = -s*t-t by ring,Complex.exp_sub]
  ring

def phase (x y : ℝ) := Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I)
def line (d R t : ℝ) : ℂ := d + ((2*Real.pi*t*R:ℝ):ℂ)*Complex.I

lemma ph (x y : ℝ) : ‖phase x y‖ = 1 := by
  rw [phase,Complex.norm_exp];simp

lemma phC : Continuous (fun x : ℝ × ℝ => phase x.1 x.2) := by unfold phase;fun_prop

@[simp] lemma reline (d R t : ℝ) : (line d R t).re = d := by simp [line]

lemma ft (g : ℝ → ℂ) (w : ℝ) : 𝓕 g w = ∫ t, phase t w * g t :=
  Real.fourier_real_eq_integral_exp_smul _ _

lemma exchange {d r : ℝ} (hd : 0 < d) (_hr : 0 < r) (X : ℝ) {φ : ℝ → ℂ}
    (cp : Continuous φ) (ip : Integrable φ) :
    (∫ x : ℝ, damp d x * 𝓕 φ ((x-X)/r)) =
      𝓕 (fun t => φ t * F (line d r⁻¹ t)) (-r⁻¹ * X) := by
  let g (x t : ℝ) := damp d x * (phase t ((x-X)/r) * φ t)
  have idm := di (d:ℂ) (by simpa using hd)
  have ig : Integrable (Function.uncurry g) (volume.prod volume) := by
    apply (idm.norm.mul_prod ip.norm).mono'
    · have h := fm
      unfold Function.uncurry g damp phase
      fun_prop
    filter_upwards with p
    simp [Function.uncurry,g,ph]
  simp_rw [ft]
  have l : (∫ x, damp d x * ∫ t, phase t ((x-X)/r) * φ t) = ∫ x, ∫ t, g x t := by
    simp only [g,integral_const_mul]
  rw [l,integral_integral_swap ig]
  apply integral_congr_ae
  filter_upwards with t
  rw [← lap _ (by simpa using hd),← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [g,damp,phase,line]
  have e : Complex.exp (-↑d * (x:ℂ)) *
      Complex.exp (↑(-2*Real.pi*t*((x-X)/r)) * Complex.I) =
      Complex.exp (↑(-2*Real.pi*t*(-r⁻¹*X)) * Complex.I) *
      Complex.exp (-((d:ℂ) + ↑(2*Real.pi*t*r⁻¹)*Complex.I) * x) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (f x : ℂ) * φ t * e

lemma right_limit (r X : ℝ) {φ : ℝ → ℂ} (cp : Continuous φ) (sp : HasCompactSupport φ) :
    Tendsto (fun d : ℝ => 𝓕 (fun t => φ t * F (line d r⁻¹ t)) (-r⁻¹*X))
      (𝓝[>] 0) (𝓝 (𝓕 (fun t => φ t * F (line 0 r⁻¹ t)) (-r⁻¹*X))) := by
  let j (p : ℝ × ℝ) := line p.1 r⁻¹ p.2
  have c : ContinuousOn (F ∘ j) (Icc (0:ℝ) 1 ×ˢ tsupport φ) :=
    FC.comp (by unfold j line;fun_prop) (by
      intro p hp; change 0 ≤ (line p.1 r⁻¹ p.2).re;simpa using hp.1.1)
  obtain ⟨C,b⟩ := (isCompact_Icc.prod sp).exists_bound_of_continuousOn c
  simp_rw [ft]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖*C) ?_ ?_
    ((cp.integrable_of_hasCompactSupport sp).norm.mul_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have a : Continuous (fun t => F (line d r⁻¹ t)) :=
      FC.comp_continuous (by unfold line;fun_prop) (by
        intro t;change 0 ≤ (line d r⁻¹ t).re;rw [reline];exact le_of_lt hd)
    exact (show Continuous (fun t => phase t (-r⁻¹*X) * (φ t * F (line d r⁻¹ t)))
      by unfold phase;fun_prop).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with d hd
    filter_upwards with t
    simp only [norm_mul,ph,one_mul]
    by_cases e : φ t = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (b (d,t) ⟨⟨hd.1.le,hd.2⟩,subset_tsupport _ e⟩)
      (norm_nonneg _)
  · filter_upwards with t
    apply tendsto_const_nhds.mul
    apply tendsto_const_nhds.mul
    apply (FC.continuousWithinAt (x:=line 0 r⁻¹ t) (by simp)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(show Continuous (fun d => line d r⁻¹ t) by unfold line;fun_prop).continuousWithinAt,
      Eventually.mono self_mem_nhdsWithin (fun d hd => by
        change 0 ≤ (line d r⁻¹ t).re;rw [reline];exact le_of_lt hd)⟩

lemma averaging {r : ℝ} (hr : 0 < r) {φ : ℝ → ℂ} {K : ℝ → ℝ}
    (cp : Continuous φ) (sp : HasCompactSupport φ) (ck : Continuous K) (ki : Integrable K)
    (ek : ∀ y : ℝ, 𝓕 φ y = (K y : ℂ)) :
    Tendsto (fun X : ℝ => ∫ y, f (X+r*y) * K y) atTop (𝓝 0) := by
  have e (X : ℝ) : (∫ x, (f x:ℂ) * K ((x-X)/r)) =
      𝓕 (fun t => φ t * F (line 0 r⁻¹ t)) (-r⁻¹ * X) := by
    have a : Tendsto (fun d : ℝ => ∫ x, damp d x * (K ((x-X)/r):ℂ)) (𝓝[>] 0)
        (𝓝 (∫ x, (f x:ℂ) * K ((x-X)/r))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (Real.log 4+5)*‖K ((x-X)/r)‖) ?_ ?_
        (((ki.comp_div hr.ne').comp_sub_right X).norm.const_mul _) ?_
      · filter_upwards with d
        have := fm
        unfold damp
        fun_prop
      · filter_upwards [self_mem_nhdsWithin] with d hd
        filter_upwards with x
        rw [norm_mul,Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (dn _ (by exact le_of_lt hd) x) (norm_nonneg _)
      · filter_upwards with x
        apply Tendsto.mul _ tendsto_const_nhds
        have u : Continuous (fun d : ℝ => damp d x) := by unfold damp;fun_prop
        simpa [damp] using u.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    refine tendsto_nhds_unique a ((right_limit r X cp sp).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with d hd
    simp_rw [← exchange (show 0 < d from hd) hr X cp (cp.integrable_of_hasCompactSupport sp),ek]
  let p (t : ℝ) := φ t * F (line 0 r⁻¹ t)
  have lim : Tendsto (𝓕 p) (cocompact ℝ) (𝓝 0) := by
    exact (Real.tendsto_integral_exp_smul_cocompact p).congr (fun w => (Real.fourier_real_eq p w).symm)
  have b : Tendsto (fun X : ℝ => -r⁻¹ * X) atTop (cocompact ℝ) :=
    (tendsto_id.const_mul_atTop_of_neg (by simp [hr] : -r⁻¹ < 0)).mono_right atBot_le_cocompact
  have c := (lim.comp b).const_mul ((|r⁻¹|:ℝ):ℂ)
  have t := Complex.continuous_re.continuousAt.tendsto.comp c
  rw [mul_zero,Complex.zero_re] at t
  apply t.congr'
  filter_upwards with X
  change (↑|r⁻¹| * 𝓕 p (-r⁻¹ * X)).re = _
  unfold p
  rw [← e,← Complex.real_smul,← integral_add_left_eq_self
    (fun x => (f x:ℂ) * K ((x-X)/r)) X,← Measure.integral_comp_mul_left]
  simp only [add_sub_cancel_left,mul_div_cancel_left₀ _ hr.ne']
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

lemma no_block {K u : ℝ → ℝ} (ck : Continuous K) (ki : Integrable K)
    (kp : ∀ y, 0 ≤ K y) (km : 0 < ∫ y, K y)
    (me : Measurable u) {C : ℝ} (ub : ∀ t, |u t| ≤ C)
    (avg : ∀ r : ℝ, 0 < r → Tendsto (fun X : ℝ => ∫ y, u (X+r*y) * K y) atTop (𝓝 0))
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∃ t : ℝ, |t-X| < δ ∧ u t < ε := by
  have c := (abs_nonneg _).trans (ub 0)
  let w (r y : ℝ) := (if |r*y| < δ then ε else -C) * K y
  have wm (r : ℝ) : Measurable (w r) := by
    exact (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const).mul ck.measurable
  have b (r y : ℝ) : ‖w r y‖ ≤ (ε+C)*K y := by
    unfold w
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kp y)]
    apply mul_le_mul_of_nonneg_right _ (kp y)
    split <;> rw [abs_le] <;> constructor <;> linarith
  have a : Tendsto (fun r : ℝ => ∫ y, w r y) (𝓝[>] 0) (𝓝 (∫ y, ε*K y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => (ε+C)*K y)
      (Eventually.of_forall fun r => (wm r).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall (b r)) (ki.const_mul _) ?_
    filter_upwards with y
    have l : Tendsto (fun r : ℝ => |r*y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const y).abs)
    apply tendsto_const_nhds.congr'
    filter_upwards [l.eventually_lt_const hd] with r hr
    simp only [w,if_pos hr]
  rw [integral_const_mul] at a
  obtain ⟨r,rb,rp⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (a.eventually_const_lt (mul_pos he km))).exists
  have wi : Integrable (w r) := (ki.const_mul (ε+C)).mono' (wm r).aestronglyMeasurable
    (Eventually.of_forall (b r))
  filter_upwards [(avg r rb).eventually_lt_const rp] with X hX
  by_contra! bad
  have i : Integrable (fun y => u (X+r*y)*K y) := by
    apply (ki.const_mul C).mono' (((me.comp (show Measurable (fun y => X+r*y)
      by fun_prop)).mul ck.measurable).aestronglyMeasurable)
    filter_upwards with y
    change ‖u (X+r*y)*K y‖ ≤ C * K y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kp _)]
    exact mul_le_mul_of_nonneg_right (ub _) (kp _)
  apply hX.not_ge
  apply integral_mono wi i
  intro y
  apply mul_le_mul_of_nonneg_right _ (kp y)
  split
  next a => exact bad _ (by simpa using a)
  next => exact (abs_le.mp (ub _)).1

lemma move (x t : ℝ) (l : x ≤ t) : h x ≤ h t * Real.exp (t-x) := by
  unfold h
  rw [Real.exp_sub,div_mul_div_comm,div_le_div_iff₀ (Real.exp_pos x)
    (mul_pos (Real.exp_pos t) (Real.exp_pos x))]
  have e := Chebyshev.psi_mono (Real.exp_le_exp.mpr l)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (Real.exp_pos t).le)
    (Real.exp_pos x).le

lemma htend : Tendsto h atTop (𝓝 1) := by
  obtain ⟨φ,K,cp,sp,ck,ki,kp,km,ek⟩ := kernel
  have a (r : ℝ) (hr : 0 < r) := averaging hr cp sp ck ki ek
  have b (r : ℝ) (hr : 0 < r) :
      Tendsto (fun X : ℝ => ∫ y, (-f (X+r*y)) * K y) atTop (𝓝 0) := by
    simpa only [neg_mul,integral_neg,neg_zero] using (a r hr).neg
  have ep : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have t : Tendsto (fun d : ℝ => (1-d)*Real.exp (-(2*d))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (show Continuous (fun d : ℝ => (1-d)*Real.exp (-(2*d)))
        by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨d,hd,v⟩ := (ep.and (t.eventually_const_lt hz)).exists
    have hit := no_block ck ki kp km fm.neg (C:=Real.log 4+5) (fun x => by
      simp only [Pi.neg_apply,abs_neg];exact fb x) b hd hd
    filter_upwards [(tendsto_atTop_add_const_right atTop (-d) tendsto_id).eventually hit,eventually_gt_atTop (2*d)]
      with x u big
    obtain ⟨y,dy,e⟩ := u
    simp only [abs_lt,id_eq] at dy
    rcases dy with ⟨dy₁,dy₂⟩
    simp only [Pi.neg_apply,f,if_pos (show 0 < y by linarith)] at e
    apply v.trans_le
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    apply le_trans _ (move y x (by linarith) |>.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show x-y ≤ 2*d by linarith)) (hb x).1))
    linarith
  · intro z hz
    have t : Tendsto (fun d : ℝ => (1+d)*Real.exp (2*d)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (show Continuous (fun d : ℝ => (1+d)*Real.exp (2*d))
        by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨d,hd,v⟩ := (ep.and (t.eventually_lt_const hz)).exists
    have hit := no_block ck ki kp km fm fb a hd hd
    filter_upwards [(tendsto_atTop_add_const_right atTop d tendsto_id).eventually hit,
      eventually_gt_atTop 0] with x u big
    obtain ⟨y,dy,e⟩ := u
    simp only [abs_lt,id_eq] at dy
    rcases dy with ⟨dy₁,dy₂⟩
    simp only [f,if_pos (show 0 < y by linarith)] at e
    apply lt_of_le_of_lt (move x y (by linarith))
    apply lt_of_le_of_lt _ v
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)

open Chebyshev Asymptotics

lemma theta_pnt : Tendsto (fun n : ℕ => theta n / n) atTop (𝓝 1) := by
  have ca := tendsto_natCast_atTop_atTop (R:=ℝ)
  have p : Tendsto (fun n : ℕ => psi n / n) atTop (𝓝 1) := by
    apply (htend.comp (Real.tendsto_log_atTop.comp ca)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,h,Real.exp_log (show 0 < (n:ℝ) by positivity)]
  obtain ⟨C,b⟩ := psi_sub_theta_le_mul_sqrt
  have u : Tendsto (fun n : ℕ => (psi n - theta n) / n) atTop (𝓝 0) := by
    have v := (tendsto_const_nhds (x:=C)).div_atTop (Real.tendsto_sqrt_atTop.comp ca)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) v
    · filter_upwards with n
      exact div_nonneg (sub_nonneg.mpr (theta_le_psi n)) (Nat.cast_nonneg _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    change _ ≤ C / Real.sqrt n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_right (b n) (Real.sqrt_nonneg _)).trans
    rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  have t := p.sub u
  rw [sub_zero] at t
  exact t.congr (fun n => by ring)

end
end PrimePosition


namespace PairedTheta
open Chebyshev Filter Finset
open scoped Topology
noncomputable section

def M (n : ℕ) := ∑ k ∈ range n, (theta (k+1:ℕ) - theta k) / ((k:ℝ)+1)
def r (k : ℕ) := theta (k+1:ℕ) / ((k:ℝ)+1) - 1
def W (n : ℕ) := ∑ k ∈ range n, r k / ((k:ℝ)+2)

lemma abel (n : ℕ) :
    M n = theta n / ((n:ℝ)+1) + W n + ((harmonic (n+1) : ℝ) - 1) := by
  induction n with
  | zero => norm_num [M,W,harmonic_succ,theta_zero]
  | succ n ih =>
    unfold M W at *
    rw [sum_range_succ,sum_range_succ,ih,harmonic_succ (n+1)]
    unfold r
    push_cast
    have e : (n:ℝ)+1+1 = n+2 := by ring
    rw [e]
    field_simp
    ring

lemma tail (h : Tendsto (fun n : ℕ => theta n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => W (2*n) - W n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h ε he)
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.dist_eq,sub_zero,W,two_mul,sum_range_add,add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ range n, |r (n+i) / (((n+i:ℕ):ℝ)+2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, ε / ((n:ℝ)+2) := by
      apply sum_le_sum
      intro i _
      have v := hN (n+i+1) (by omega)
      rw [Real.dist_eq] at v
      have a : |r (n+i)| < ε := by simpa only [r,Nat.cast_add,Nat.cast_one] using v
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<((n+i:ℕ):ℝ)+2)]
      exact (div_le_div_of_nonneg_right a.le (by positivity)).trans
        (div_le_div_of_nonneg_left he.le (by positivity) (by push_cast;linarith))
    _ < ε := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith

lemma dyadic (h : Tendsto (fun n : ℕ => theta n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => M (2*n) - M n) atTop (𝓝 (Real.log 2)) := by
  have c := tendsto_natCast_atTop_atTop (R:=ℝ)
  have d : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by simp;omega) tendsto_id
  have a : Tendsto (fun n : ℕ => theta n / ((n:ℝ)+1)) atTop (𝓝 1) := by
    have z := h.div ((tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop c)) (by norm_num)
    rw [add_zero,div_one] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply]
    have p : 0 < (n:ℝ) := by positivity
    field_simp
  have t : Tendsto (fun n : ℕ => (harmonic (n+1) : ℝ) - Real.log n)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have v := Real.tendsto_harmonic_sub_log.add ((tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) c).inv_tendsto_atTop)
    rw [add_zero] at v
    exact v.congr fun n => by simp [harmonic_succ,Pi.inv_apply];ring
  have v := ((((a.comp d).sub a).add (tail h)).add ((t.comp d).sub t)).add_const (Real.log 2)
  simp only [sub_self,add_zero,zero_add] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,abel,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
  ring

def E (k : ℕ) := (theta (2*k+1:ℕ) - theta (2*k:ℕ)) / ((2*(k:ℝ)+1)*(k+1))

lemma corr : ∃ c : ℝ, Tendsto (fun n => ∑ k ∈ range n, E k) atTop (𝓝 c) := by
  let B (k : ℕ) := theta (2*k:ℕ)
  let C := Real.log 4
  have hC : 0 < C := Real.log_pos (by norm_num)
  have upper (n : ℕ) : B n ≤ C*(2*n) := by
    simpa [B,C] using theta_le_log4_mul_x (x:=((2*n:ℕ):ℝ)) (by positivity)
  have diff (k : ℕ) : 0 ≤ E k ∧ E k ≤ (B (k+1)-B k) / ((k:ℝ)+1)^2 := by
    have v : theta (2*k:ℕ) ≤ theta (2*k+1:ℕ) := theta_mono (by exact_mod_cast show 2*k ≤ 2*k+1 by omega)
    have w : theta (2*k+1:ℕ) ≤ B (k+1) :=
      theta_mono (by exact_mod_cast show 2*k+1 ≤ 2*(k+1) by omega)
    unfold E
    refine ⟨div_nonneg (by linarith) (by positivity),?_⟩
    exact (div_le_div_of_nonneg_right (sub_le_sub w (le_refl _)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith))
  have aux (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ C*(2*(x+1))) :
      y / (x+1)^2 - y / (x+2)^2 ≤ 4*C/(x+1) - 4*C/(x+2) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ 2*x+3),
      mul_pos hC (by positivity : 0 < x+1)]
  have bound (n : ℕ) : ∑ k ∈ range n, E k ≤
      4*C - 4*C/((n:ℝ)+1) + B n/((n:ℝ)+1)^2 := by
    induction n with
    | zero => simp [B,theta_zero]
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
      have q := aux n (B (n+1)) (by positivity) (by simpa using upper (n+1))
      linarith only [ih,q,show E n ≤ B (n+1)/((n:ℝ)+1)^2 - B n/((n:ℝ)+1)^2
        by rw [← sub_div]; exact (diff n).2]
  refine ⟨_,tendsto_atTop_ciSup (monotone_nat_of_le_succ ?_) ?_⟩
  · intro n
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (diff n).1
  · refine ⟨4*C,?_⟩
    rintro _ ⟨n,rfl⟩
    have u : B n/((n:ℝ)+1)^2 ≤ 4*C/((n:ℝ)+1) := by
      rw [sq,← div_div] 
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [upper n]
    linarith only [bound n,u]


lemma combine (n : ℕ) :
    let D (n : ℕ) := theta (2*(n:ℝ)) - 2*theta n
    ∑ k ∈ range n, (D (k+1) - D k) / ((k:ℝ)+1) =
      2*(M (2*n)-M n) - ∑ k ∈ range n, E k := by
  intro D
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    unfold M
    rw [Nat.mul_succ, sum_range_succ (n:=2*n+1), sum_range_succ (n:=2*n),
      sum_range_succ (n:=n)]
    unfold E D
    push_cast
    rw [show 2*(n:ℝ)+1+1=2*(n+1) by ring]
    field_simp
    ring

end
end PairedTheta

open PairedTheta Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a166574_R1_H2_R1.H1 := by
  obtain ⟨c,hc⟩ := corr
  refine ⟨2*Real.log 2-c,?_⟩
  exact (((dyadic PrimePosition.theta_pnt).const_mul 2).sub hc).congr (fun n => (combine n).symm)
