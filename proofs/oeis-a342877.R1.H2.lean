import OMAReductions.R_oeis_a342877_R1
import Mathlib

-- Credit: @Zihanbubu
-- Prime positions via a compact-frequency Tauberian argument.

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

Finally remove prime powers and the log weight, invert at prime
indices, and bound the exceptional set by a fixed initial segment.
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

open Chebyshev Asymptotics OMA.S_oeis_a342877

-- Remove the logarithmic weight, as in our A166574.R1.H2 submission.
lemma unweight : Tendsto (fun n : ℕ =>
    ((Nat.primeCounting n:ℝ)*Real.log n - theta n) / n) atTop (𝓝 0) := by
  have h := integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e := primeCounting_eq_theta_div_log_add_integral a
  rw [Nat.floor_natCast] at e
  dsimp only [Function.comp_apply]
  rw [e]
  have p : 0 < Real.log n := Real.log_pos (by linarith)
  have q : (0:ℝ) < n := by linarith
  field_simp
  ring

lemma pnt : Tendsto (fun n : ℕ =>
    (Nat.primeCounting n:ℝ)*Real.log n / n) atTop (𝓝 1) := by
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
  have t := (p.sub u).add unweight
  rw [sub_zero,add_zero] at t
  exact t.congr (fun n => by ring)

lemma index_limit : Tendsto (fun n : ℕ =>
    (avg (n+1) : ℝ) / Real.log ((n:ℝ)+2)) atTop (𝓝 1) := by
  let P := Nat.nth Nat.Prime
  have hP : Tendsto P atTop atTop := (Nat.nth_strictMono
    Nat.infinite_setOfPred_prime).tendsto_atTop
  have cn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have cp : Tendsto (fun i => (P i:ℝ)) atTop atTop := cn.comp hP
  have pr (i : ℕ) : (1:ℝ) < P i := by exact_mod_cast (Nat.prime_nth_prime i).one_lt
  have pc (i : ℕ) : Nat.primeCounting (P i) = i+1 := by
    change Nat.count Nat.Prime (P i+1) = i+1
    rw [Nat.count_succ,if_pos (Nat.prime_nth_prime i)]
    exact congrArg (· + 1) (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i)
  let A (i : ℕ) := ((i:ℝ)+2)*Real.log (P i)/P i
  have a : Tendsto A atTop (𝓝 1) := by
    have t := (pnt.comp hP).add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp cp)
    rw [add_zero] at t
    apply t.congr
    intro i
    simp only [Function.comp_apply,A,pc,Nat.cast_succ,id_eq]
    ring
  have t := Real.tendsto_log_atTop.comp cp
  have b : Tendsto (fun i : ℕ => Real.log ((i:ℝ)+2)/Real.log (P i)) atTop (𝓝 1) := by
    have c := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t)
    have g := ((a.log one_ne_zero).div_atTop t).sub c
    have l := g.add (tendsto_const_nhds (x:=(1:ℝ)))
    rw [sub_zero,zero_add] at l
    apply l.congr
    intro i
    have p := pr i
    have u := Real.log_pos p
    have w : 0 < (P i:ℝ) := by linarith
    simp only [Function.comp_apply,A,id_eq]
    rw [Real.log_div (by positivity) w.ne',Real.log_mul (by positivity) u.ne']
    field_simp
    ring
  have c := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop cp
  have d := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop cn
  have r := (((tendsto_const_nhds (x:=(1:ℝ))).sub c).mul (d.const_add 1)).div
    (a.mul b) (by norm_num)
  norm_num at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := pr n
  have u := Real.log_pos p
  have w : 0 < (P n:ℝ) := by linarith
  have z := Real.log_pos (show 1 < (n:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  simp only [avg,Nat.add_sub_cancel,Nat.nth_prime_zero_eq_two,Rat.cast_div,Rat.cast_sub,
    Rat.cast_natCast,Nat.cast_succ,add_sub_cancel_right,A,Pi.div_apply]
  norm_num [Rat.cast_add]
  change (1-2/(P n:ℝ)) * (1+2/(n:ℝ)) /
    ((((n:ℝ)+2)*Real.log (P n)/P n)*(Real.log ((n:ℝ)+2)/Real.log (P n))) =
    ((P n:ℝ)-2)/n/Real.log ((n:ℝ)+2)
  field_simp

theorem gap_average : OMA.R_oeis_a342877_R1.H2 := by
  intro d hd
  have a : ∀ᶠ i : ℕ in atTop, |(avg (i-1):ℝ) - Real.log i| ≤ d*Real.log i := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp index_limit) d hd)
    filter_upwards [eventually_ge_atTop (N+2)] with i hi
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    have hm := hN m (by omega)
    rw [Real.dist_eq,div_sub_one (Real.log_pos
      (show 1 < (m:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) m])).ne',abs_div,
      abs_of_pos (Real.log_pos (show 1 < (m:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) m])),
      div_lt_iff₀ (Real.log_pos (show 1 < (m:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) m]))] at hm
    rw [show 2+m-1 = m+1 by omega,Nat.cast_add,Nat.cast_ofNat,add_comm (2:ℝ)]
    exact hm.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp a
  apply squeeze_zero _ _ ((tendsto_const_nhds (x:=(N:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  · intro n
    apply div_nonneg _ (Nat.cast_nonneg n)
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ i ∈ Finset.Icc 3 n, (if i < N then (1:ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases e : i < N
      · rw [if_pos e]; split <;> simp
      · rw [if_neg e,if_pos (hN i (le_of_not_gt e))]
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      have inc : ((Finset.Icc 3 n).filter (fun i => i < N)) ⊆ Finset.range N :=
        fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      simpa using (show (((Finset.Icc 3 n).filter (fun i => i < N)).card:ℝ) ≤
        ((Finset.range N).card:ℝ) by exact_mod_cast Finset.card_le_card inc)

end
end PrimePosition

theorem OMA.solution : OMA.R_oeis_a342877_R1.H2 := PrimePosition.gap_average
