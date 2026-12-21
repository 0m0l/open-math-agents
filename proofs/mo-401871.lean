import OMAStatements.S_mo_401871
import Mathlib

/-!
# Rapid decay and a low-frequency obstruction for the Weber analogue

Source: https://mathoverflow.net/questions/401871
Credit: @Cameron-Lyons

Split the series according to the sign s = ±1. The resulting functions
satisfy θ²u = 4sx u for θ = x d/dx. For the oscillatory sign, use energy.
For the other sign, sum two bounds on harmonic numbers against the series
weights. A constant Wronskian upgrades the resulting relative estimate
to an absolute one. No special-function asymptotics are needed.

For an arbitrary admissible weight, the single transform cannot vanish on
a tail. The differential equation gives factorial bounds for its derivatives
on each positive half-line. A real-variable Taylor argument propagates
vanishing to the origin, contradicting the logarithmic leading term there.
Keeping one large scale fixed and sending the other to zero proves the
unboundedness of the two-variable kernel.

For the smooth example, integrate the Lagrange identity against the
weight times a Laurent polynomial. Keep both the wave and its normalized
Euler derivative in the induction. A step costs one factor of the sum of
the square-root frequencies, absorbed by the difference of eigenvalues.
This proves the rapid bound without a restriction on their ratio.
-/

namespace OMA.S_mo_401871

open Filter Set Function MeasureTheory Real
open scoped Topology BigOperators

noncomputable section

/-! ## Series and Euler equations -/

/-- We only need the zeroth, first and second moments, with or without
a harmonic number. Allow any multiplier of at most geometric growth. -/
def Tame (a : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ k, |a k| ≤ C ^ k

def harm (k : ℕ) : ℝ := harmonic k

lemma harm_succ (k : ℕ) : harm (k+1) = harm k + 1 / (k+1 : ℝ) := by
  simp [harm, one_div]

lemma tame_one : Tame (fun _ => 1) :=
  ⟨1, one_pos, fun k => by simp⟩

lemma tame_nat : Tame (fun k => k) := by
  refine ⟨2, by norm_num, fun k => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  change (k : ℝ) ≤ 2 ^ k
  exact_mod_cast (k.lt_two_pow_self.le)

lemma tame_harm : Tame harm := by
  obtain ⟨C,hC,H⟩ := tame_nat
  refine ⟨C,hC,fun k => le_trans ?_ (H k)⟩
  have h : 0 ≤ harm k ∧ harm k ≤ k := by
    induction k with
    | zero => simp [harm, harmonic_zero]
    | succ n ih =>
      rw [harm_succ, Nat.cast_succ]
      exact ⟨add_nonneg ih.1 (by positivity), add_le_add ih.2
        (div_le_self zero_le_one (by simp))⟩
  simpa [abs_of_nonneg h.1] using h.2

lemma Tame.step {a : ℕ → ℝ} (ha : Tame a) : Tame (fun k => (k : ℝ) * a k) := by
  obtain ⟨c,hc,h⟩ := ha
  obtain ⟨d,hd,g⟩ := tame_nat
  refine ⟨d*c,mul_pos hd hc,fun k => ?_⟩
  rw [abs_mul, mul_pow]
  exact mul_le_mul (g k) (h k) (abs_nonneg _) (by positivity)

def u (s x : ℝ) (k : ℕ) : ℝ := (4*s*x)^k / ((k.factorial : ℝ)^2)

def series (s : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, a k * u s x k

lemma Tame.bound {a : ℕ → ℝ} (ha : Tame a) (s R : ℝ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k x, |x| ≤ R → ‖a k * u s x k‖ ≤ b k := by
  obtain ⟨C,hC,H⟩ := ha
  refine ⟨_, Real.summable_pow_div_factorial (C*(|4*s| * R)), fun k x hx => ?_⟩
  have hf : (1:ℝ) ≤ k.factorial := by exact_mod_cast (Nat.factorial_pos k)
  rw [Real.norm_eq_abs, u, abs_mul, abs_div, abs_pow, abs_mul, abs_of_nonneg
    (show 0 ≤ (k.factorial : ℝ)^2 by positivity), mul_pow C, ← mul_div_assoc]
  apply div_le_div₀ (by have := le_trans (abs_nonneg x) hx; positivity) _ (by positivity)
    (show (k.factorial : ℝ) ≤ (k.factorial : ℝ)^2 by nlinarith)
  exact mul_le_mul (H k) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) k) (by positivity) (by positivity)

lemma Tame.sum {a : ℕ → ℝ} (ha : Tame a) (s x : ℝ) :
    Summable (fun k => a k * u s x k) := by
  obtain ⟨b,hb,H⟩ := ha.bound s |x|
  exact .of_norm_bounded hb fun k => H k x le_rfl

lemma Tame.cont {a : ℕ → ℝ} (ha : Tame a) (s : ℝ) :
    Continuous (series s a) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨b,hb,H⟩ := ha.bound s (|x|+1)
  have h : ContinuousOn (series s a) {y : ℝ | |y| < |x|+1} :=
    continuousOn_tsum (f := fun k t => a k * u s t k)
      (fun k => by unfold u; fun_prop) hb (fun k t ht => H k t (le_of_lt ht))
  exact h.continuousAt (continuous_abs.continuousAt.eventually_lt
    (continuousAt_const) (by simp))

lemma series_zero (s : ℝ) (a : ℕ → ℝ) : series s a 0 = a 0 := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [u]
  · intro k hk
    simp [u, zero_pow hk]

lemma u_theta (s : ℝ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun z => u s z k) ((k : ℝ) * u s x k / x) x := by
  unfold u
  convert! (((hasDerivAt_id' x).const_mul (4*s)).pow k).div_const
    ((k.factorial : ℝ)^2) using 1
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp

lemma Tame.diff {a : ℕ → ℝ} (ha : Tame a) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (series s a) (series s (fun k => (k : ℝ) * a k) x / x) x := by
  obtain ⟨b,hb,H⟩ := ha.step.bound s (x+1)
  have hi : x ∈ Ioo (x/2) (x+1) := ⟨by linarith, by linarith⟩
  unfold series
  rw [← tsum_div_const]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k t => a k * u s t k) (g' := fun k t => (k:ℝ) * a k * u s t k / t)
    (hb.div_const (x/2)) isOpen_Ioo isPreconnected_Ioo ?_ ?_ hi (ha.sum s x) hi
  · intro k y hy
    have hy' : 0 < y := lt_trans (by positivity) hy.1
    convert! (u_theta s hy' k).const_mul (a k) using 1
    ring
  · intro k y hy
    have hy' : 0 < y := lt_trans (by positivity) hy.1
    rw [norm_div, Real.norm_of_nonneg hy'.le]
    have h := H k y (by rw [abs_of_pos hy']; exact hy.2.le)
    exact div_le_div₀ ((norm_nonneg _).trans h) h (by positivity) hy.1.le

lemma u_succ (s x : ℝ) (k : ℕ) :
    (k+1 : ℝ)^2 * u s x (k+1) = 4*s*x * u s x k := by
  rw [u,u,pow_succ (4*s*x),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

def I (s : ℝ) := series s (fun _ => 1)
def J (s : ℝ) := series s (fun k => (k:ℝ))
def H (s : ℝ) := series s harm
def L (s : ℝ) := series s (fun k => (k:ℝ) * harm k)

lemma sum_u (s x : ℝ) : HasSum (u s x) (I s x) := by
  unfold I series
  simpa using (tame_one.sum s x).hasSum

lemma sum_J (s x : ℝ) : HasSum (fun k : ℕ => (k:ℝ) * u s x k) (J s x) :=
  (tame_nat.sum s x).hasSum

lemma sum_H (s x : ℝ) : HasSum (fun k => harm k * u s x k) (H s x) :=
  (tame_harm.sum s x).hasSum

section

lemma sum_J2 (s x : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ) * k * u s x k) (4*s*x * I s x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_succ]
  apply ((sum_u s x).mul_left (4*s*x)).congr_fun
  intro k
  rw [← sq]
  exact u_succ s x k

lemma sum_shift (s x : ℝ) :
    HasSum (fun k : ℕ => (k+1:ℝ) * u s x (k+1)) (J s x) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (sum_J s x)

lemma sum_L2 (s x : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ) * (k * harm k) * u s x k) (4*s*x * H s x + J s x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_succ]
  apply (((sum_H s x).mul_left (4*s*x)).add (sum_shift s x)).congr_fun
  intro k
  rw [harm_succ, show 4*s*x * (harm k * u s x k) = harm k * (4*s*x * u s x k) by ring,
    ← u_succ]
  field_simp

variable (s : ℝ) {x : ℝ}

lemma dI (hx : 0 < x) : HasDerivAt (I s) (J s x / x) x := by
  simpa [I, J] using tame_one.diff s hx

lemma dJ (hx : 0 < x) : HasDerivAt (J s) (4*s * I s x) x := by
  have h := tame_nat.diff s hx
  unfold series at h
  rw [(sum_J2 s x).tsum_eq, show 4*s*x * I s x / x = 4*s * I s x by field_simp] at h
  exact h

lemma dH (hx : 0 < x) : HasDerivAt (H s) (L s x / x) x := tame_harm.diff s hx

lemma dL (hx : 0 < x) : HasDerivAt (L s) (4*s * H s x + J s x / x) x := by
  have h := tame_harm.step.diff s hx
  unfold series at h
  rw [(sum_L2 s x).tsum_eq,
    show (4*s*x * H s x + J s x) / x = 4*s * H s x + J s x / x by field_simp] at h
  exact h

end

section

def ell (x : ℝ) : ℝ := log (2 * √x) + eulerMascheroniConstant

def wave (s x : ℝ) : ℝ := H s x - ell x * I s x
def flux (s x : ℝ) : ℝ := L s x - ell x * J s x - I s x / 2

variable (s : ℝ) {x : ℝ}

lemma ell_eq (hx : 0 < x) : ell x = log 2 + log x / 2 + eulerMascheroniConstant := by
  rw [ell, log_mul (by norm_num) (by positivity), log_sqrt hx.le]

lemma dell (hx : 0 < x) : HasDerivAt ell (1 / (2*x)) x := by
  have h := (((Real.hasDerivAt_log hx.ne').div_const 2).const_add (log 2)).add_const
    eulerMascheroniConstant
  have hd : x⁻¹ / 2 = 1 / (2*x) := by ring
  rw [hd] at h
  exact h.congr_of_eventuallyEq (eventually_gt_nhds hx |>.mono fun _ hy => ell_eq hy)

lemma dwave (hx : 0 < x) : HasDerivAt (wave s) (flux s x / x) x := by
  convert! (dH s hx).sub ((dell hx).mul (dI s hx)) using 1
  unfold flux
  ring

lemma dflux (hx : 0 < x) : HasDerivAt (flux s) (4*s * wave s x) x := by
  convert! ((dL s hx).sub ((dell hx).mul (dJ s hx))).sub ((dI s hx).div_const 2) using 1
  unfold wave
  ring

lemma sum_wave (s x : ℝ) :
    HasSum (fun k => (harm k - ell x) * u s x k) (wave s x) := by
  apply ((sum_H s x).sub ((sum_u s x).mul_left (ell x))).congr_fun
  intro k
  ring

lemma input_eq (x : ℝ) : besselInput x = 4 / π * (wave 1 x + wave (-1) x) := by
  apply congrArg (4 / π * ·)
  apply HasSum.tsum_eq
  apply ((sum_wave 1 x).add (sum_wave (-1) x)).congr_fun
  intro k
  change (1 + (-1 : ℝ)^k) * (harm k - ell x) * (4*x)^k / (k.factorial : ℝ)^2 = _
  simp only [u, mul_one, show 4*(-1:ℝ)*x = -1 * (4*x) by ring, mul_pow (-1 : ℝ)]
  ring

lemma wave_cont : ContinuousOn (wave s) (Ioi 0) :=
  fun _ hx => (dwave s hx).continuousAt.continuousWithinAt

lemma flux_cont : ContinuousOn (flux s) (Ioi 0) :=
  fun _ hx => (dflux s hx).continuousAt.continuousWithinAt

lemma input_cont : ContinuousOn besselInput (Ioi 0) := by
  simp_rw [funext input_eq]
  exact continuousOn_const.mul ((wave_cont 1).add (wave_cont (-1)))

end

/-! ## The positive series and its cancellation -/

section

variable {x : ℝ}

lemma u_nonneg (hx : 0 < x) (k : ℕ) : 0 ≤ u 1 x k := by
  unfold u
  positivity

lemma I_lower (hx : 0 < x) : 1 + 4*x ≤ I 1 x := by
  have h := (sum_u 1 x).summable.sum_le_tsum (Finset.range 2) (fun k _ => u_nonneg hx k)
  rw [(sum_u 1 x).tsum_eq] at h
  simpa [Finset.sum_range_succ,u] using h

lemma I_pos (hx : 0 < x) : 0 < I 1 x := lt_of_lt_of_le (by positivity) (I_lower hx)

lemma J_lower (hx : 0 < x) : I 1 x - 1 ≤ J 1 x := by
  have h : HasSum (fun k : ℕ => u 1 x (k+1)) (I 1 x - 1) := by
    simpa [show u 1 x 0 = 1 by simp [u]] using (hasSum_nat_add_iff' 1).mpr (sum_u 1 x)
  exact hasSum_le (fun k => le_mul_of_one_le_left (u_nonneg hx (k+1)) (by simp)) h (sum_shift 1 x)

lemma J_upper (hx : 0 < x) : J 1 x ≤ 2 * √x * I 1 x := by
  let d := 2 * √x
  have hd : 0 < d := by unfold d; positivity
  have he : d^2 = 4*x := by unfold d; rw [mul_pow, sq_sqrt hx.le]; ring
  have h : 2*d * J 1 x ≤ 4*1*x * I 1 x + d^2 * I 1 x := by
    apply hasSum_le _ ((sum_J 1 x).mul_left (2*d))
      ((sum_J2 1 x).add ((sum_u 1 x).mul_left (d^2)))
    intro k
    nlinarith only [mul_nonneg (sq_nonneg ((k:ℝ)-d)) (u_nonneg hx k)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  change 2*d * J 1 x ≤ 2*d * (d * I 1 x)
  nlinarith only [h, congrArg (· * I 1 x) he]

lemma sum_inv (hx : 0 < x) :
    HasSum (fun k : ℕ => u 1 x k / (k+1:ℝ)) (J 1 x / (4*x)) := by
  apply ((sum_shift 1 x).div_const (4*x)).congr_fun
  intro k
  field_simp
  simpa [mul_comm, mul_left_comm, mul_assoc] using (u_succ 1 x k).symm

end

lemma log_two_sided (k : ℕ) {d : ℝ} (hd : 0 < d) :
    1 - (d+1) / (k+1 : ℝ) ≤ harm k - (log d + eulerMascheroniConstant) ∧
    harm k - (log d + eulerMascheroniConstant) ≤ (k+1 : ℝ) / d - 1 := by
  have g := eulerMascheroniConstant_lt_eulerMascheroniSeq' (k+1)
  rw [eulerMascheroniSeq', if_neg (Nat.succ_ne_zero k), Nat.cast_succ,
    ← show harm (k+1) = (harmonic (k+1) : ℝ) by rfl, harm_succ] at g
  have g' : harm k - log (k+1:ℝ) < eulerMascheroniConstant :=
    eulerMascheroniSeq_lt_eulerMascheroniConstant k
  constructor
  · have hl := log_le_sub_one_of_pos (show 0 < d/(k+1:ℝ) by positivity)
    rw [log_div hd.ne' (by positivity)] at hl
    rw [add_div]
    linarith
  · have hl := log_le_sub_one_of_pos (show 0 < (k+1:ℝ)/d by positivity)
    rw [log_div (by positivity) hd.ne'] at hl
    linarith

/-- A rough cancellation bound from the first two moments suffices to
identify the recessive solution using its Wronskian. -/
lemma wave_relative {x : ℝ} (hx : 0 < x) : |wave 1 x| ≤ I 1 x / (2*√x) := by
  let d := 2 * √x
  have hd : 0 < d := by unfold d; positivity
  have he : d^2 = 4*x := by unfold d; rw [mul_pow, sq_sqrt hx.le]; ring
  have hu : J 1 x ≤ d * I 1 x := J_upper hx
  rw [abs_le]
  constructor
  · have hb : J 1 x / (4*x) ≤ I 1 x / d := by
      rw [← he]
      field_simp
      linarith
    have hi := mul_le_mul_of_nonneg_left hb (show 0 ≤ d+1 by positivity)
    have hh : I 1 x - (d+1)*(J 1 x / (4*x)) ≤ wave 1 x := by
      apply hasSum_le _ ((sum_u 1 x).sub ((sum_inv hx).mul_left (d+1))) (sum_wave 1 x)
      intro k
      convert! mul_le_mul_of_nonneg_right (log_two_sided k hd).1 (u_nonneg hx k) using 1
      ring
    change -(I 1 x / d) ≤ wave 1 x
    have hh' : d*(I 1 x / d) = I 1 x := by field_simp
    linarith
  · have hh : wave 1 x ≤ (J 1 x + I 1 x)/d - I 1 x := by
      apply hasSum_le _ (sum_wave 1 x)
        ((((sum_J 1 x).add (sum_u 1 x)).div_const d).sub (sum_u 1 x))
      intro k
      convert! mul_le_mul_of_nonneg_right (log_two_sided k hd).2 (u_nonneg hx k) using 1
      ring
    refine hh.trans ?_
    change (J 1 x + I 1 x) / d - I 1 x ≤ I 1 x / d
    field_simp
    linarith

def W (x : ℝ) := I 1 x * L 1 x - H 1 x * J 1 x - (I 1 x)^2 / 2

lemma wronskian {x : ℝ} (hx : 0 < x) :
    I 1 x * flux 1 x - wave 1 x * J 1 x = -1/2 := by
  have hc : Continuous W :=
    (((tame_one.cont 1).mul (tame_harm.step.cont 1)).sub
      ((tame_harm.cont 1).mul (tame_nat.cont 1))).sub (((tame_one.cont 1).pow 2).div_const 2)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt W 0 t := by
    convert! (((dI 1 ht.1).mul (dL 1 ht.1)).sub
      ((dH 1 ht.1).mul (dJ 1 ht.1))).sub (((dI 1 ht.1).pow 2).div_const 2) using 1
    ring
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hx hc.continuousOn hd
  have hz : W 0 = -1/2 := by norm_num [W, I, J, L, H, series_zero]
  rw [sub_zero, eq_div_iff hx.ne', zero_mul, hz] at h
  unfold W at h
  unfold flux wave
  linarith

def ratio (x : ℝ) := wave 1 x / I 1 x

lemma ratio_lim : Tendsto ratio atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      (tendsto_sqrt_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num)))
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hi := I_pos hx
  rw [Function.comp_apply, ratio, abs_div, abs_of_pos hi, div_le_iff₀ hi, div_mul_eq_mul_div]
  simpa using wave_relative hx

lemma dratio {x : ℝ} (hx : 0 < x) :
    HasDerivAt ratio (-1 / (2*x * (I 1 x)^2)) x := by
  have hi := I_pos hx
  have hw := wronskian hx
  convert! (dwave 1 hx).div (dI 1 hx) hi.ne' using 1
  field_simp
  linarith

lemma mono_tail {f g : ℝ → ℝ} (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 1 ≤ x → 0 ≤ g x) : MonotoneOn f (Ici 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => hp x (interior_subset hx)

lemma anti_tail {f g : ℝ → ℝ} (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 1 ≤ x → g x ≤ 0) : AntitoneOn f (Ici 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ici _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => hp x (interior_subset hx)

def envelope (x : ℝ) := ratio x - 1 / (2 * (I 1 x)^2)

lemma envelope_mono : MonotoneOn envelope (Ici 1) := by
  apply mono_tail (g := fun x => (2*J 1 x - I 1 x) / (2*x * (I 1 x)^3))
  · intro x hx
    have hx' : 0 < x := by linarith
    have hi := I_pos hx'
    convert! (dratio hx').sub (hasDerivAt_const x (1:ℝ) |>.div
      (((dI 1 hx').pow 2).const_mul 2) (by simp; positivity)) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · intro x hx
    have hx' : 0 < x := by linarith
    have hi := I_pos hx'
    exact div_nonneg (by linarith [J_lower hx', I_lower hx']) (by positivity)

lemma wave_plus {x : ℝ} (hx : 1 ≤ x) : 0 ≤ wave 1 x ∧ wave 1 x ≤ 1 := by
  have hx' : 0 < x := by linarith
  have hi := I_pos hx'
  have hm : AntitoneOn ratio (Ici 1) := by
    apply anti_tail (g := fun y => -1 / (2*y * (I 1 y)^2))
    · exact fun y hy => dratio (by linarith)
    · intro y hy
      have hy' : 0 < y := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hl : 0 ≤ ratio x := by
    apply le_of_tendsto ratio_lim
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hm hx (hx.trans hy) hy
  have hu : envelope x ≤ 0 := by
    apply ge_of_tendsto ratio_lim
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (envelope_mono hx (hx.trans hy) hy).trans (sub_le_self _ (by positivity))
  unfold envelope ratio at hu
  unfold ratio at hl
  refine ⟨by simpa using (le_div_iff₀ hi).mp hl, ?_⟩
  field_simp at hu
  nlinarith [I_lower hx']

/-! ## Energy and global estimates -/

lemma flux_plus {x : ℝ} (hx : 1 ≤ x) : |flux 1 x| ≤ 2 * (1 + √x) := by
  have hx' : 0 < x := by linarith
  have hi := I_pos hx'
  have hw := wronskian hx'
  have h := wave_plus hx
  have hj : 0 ≤ J 1 x := by linarith [J_lower hx', I_lower hx']
  have hm := mul_le_mul_of_nonneg_right h.2 hj
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hi
    nlinarith [I_lower hx', mul_nonneg h.1 hj, mul_nonneg hi.le (sqrt_nonneg x)]
  · apply le_of_mul_le_mul_left _ hi
    nlinarith [J_upper hx']

def energy (x : ℝ) := wave (-1) x ^ 2 + flux (-1) x ^ 2 / (4*x)

lemma energy_anti : AntitoneOn energy (Ici 1) := by
  apply anti_tail (g := fun x => -(flux (-1) x ^ 2) / (4*x^2))
  · intro x hx
    have hp : 0 < x := by linarith
    convert! ((dwave (-1) hp).pow 2).add (((dflux (-1) hp).pow 2).div
      ((hasDerivAt_id' x).const_mul 4) (by positivity)) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · exact fun _ _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)

lemma large_minus {x : ℝ} (hx : 1 ≤ x) :
    |wave (-1) x| ≤ √(energy 1) ∧ |flux (-1) x| ≤ 2 * √(energy 1) * √x := by
  have hp : 0 < x := by linarith
  have h := energy_anti (mem_Ici.mpr le_rfl) hx hx
  change wave (-1) x ^ 2 + flux (-1) x ^ 2 / (4*x) ≤ energy 1 at h
  have he : 0 ≤ energy 1 := le_trans (by positivity) h
  constructor
  · exact abs_le_sqrt (by linarith [show 0 ≤ flux (-1) x ^ 2 / (4*x) by positivity])
  · have hb := (div_le_iff₀ (show 0 < 4*x by positivity)).mp
      (show flux (-1) x ^ 2 / (4*x) ≤ energy 1 by linarith [sq_nonneg (wave (-1) x)])
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, mul_pow,
      sq_sqrt he, sq_sqrt hp.le]
    linarith

def lg (x : ℝ) := 1 + |log x|
lemma lg_ge (x : ℝ) : 1 ≤ lg x := by unfold lg; simp
lemma lg_pos (x : ℝ) : 0 < lg x := one_pos.trans_le (lg_ge x)

def regular (s x : ℝ) := H s x - (log 2 + eulerMascheroniConstant) * I s x
def regFlux (s x : ℝ) := L s x - (log 2 + eulerMascheroniConstant) * J s x - I s x / 2

lemma regular_cont (s : ℝ) : Continuous (regular s) :=
  (tame_harm.cont s).sub (continuous_const.mul (tame_one.cont s))

lemma regFlux_cont (s : ℝ) : Continuous (regFlux s) :=
  ((tame_harm.step.cont s).sub (continuous_const.mul (tame_nat.cont s))).sub
    ((tame_one.cont s).div_const 2)

lemma decompose (s : ℝ) {x : ℝ} (hx : 0 < x) :
    wave s x = regular s x - log x * (I s x / 2) ∧
    flux s x = regFlux s x - log x * (J s x / 2) := by
  unfold wave regular flux regFlux
  rw [ell_eq hx]
  constructor <;> ring

lemma local_bound {A B : ℝ → ℝ} (ha : Continuous A) (hb : Continuous B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, |A x - log x * B x| ≤ C * lg x := by
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨d,hd⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuousOn
  refine ⟨max 1 (max c d), le_max_left _ _, fun x hx => ?_⟩
  apply (abs_sub _ _).trans
  rw [abs_mul, lg, mul_add, mul_one, mul_comm _ |log x|]
  simp only [Real.norm_eq_abs] at hc hd
  exact add_le_add ((hc x hx).trans (le_max_of_le_right (le_max_left _ _)))
    (mul_le_mul_of_nonneg_left ((hd x hx).trans (le_max_of_le_right (le_max_right _ _)))
      (abs_nonneg _))

lemma lg_small {a t x : ℝ} (ha : 0 < a) (ht : a ≤ t) (hx : 0 < x) (h : t*x ≤ 1) :
    lg (t*x) ≤ lg a * lg x := by
  have hl := log_le_log (mul_pos ha hx) (mul_le_mul_of_nonneg_right ht hx.le)
  rw [log_mul ha.ne' hx.ne'] at hl
  unfold lg
  rw [abs_of_nonpos (log_nonpos (mul_nonneg (ha.le.trans ht) hx.le) h)]
  nlinarith [neg_le_abs (log a), neg_le_abs (log x), mul_nonneg (abs_nonneg (log a))
    (abs_nonneg (log x))]

def SignOK (s : ℝ) : Prop := s = 1 ∨ s = -1

lemma large_bound {s : ℝ} (hs : SignOK s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |wave s x| ≤ C ∧ |flux s x| ≤ C * (1 + √x) := by
  rcases hs with rfl | rfl
  · refine ⟨2, by norm_num, fun x hx => ⟨?_, flux_plus hx⟩⟩
    rw [abs_of_nonneg (wave_plus hx).1]
    linarith [(wave_plus hx).2]
  · refine ⟨1 + 2 * √(energy 1), by simp, fun x hx => ⟨?_,?_⟩⟩
    · linarith [(large_minus hx).1, sqrt_nonneg (energy 1)]
    · linarith [(large_minus hx).2, sqrt_nonneg (energy 1), sqrt_nonneg x]

lemma estimates {s : ℝ} (hs : SignOK s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a t x : ℝ, 0 < a → a ≤ t → 0 < x →
      |wave s (t*x)| ≤ C * lg a * lg x ∧
      |flux s (t*x)| ≤ C * lg a * lg x * (1 + √(t*x)) := by
  obtain ⟨b,hb,B⟩ := local_bound (regular_cont s) ((tame_one.cont s).div_const 2)
  obtain ⟨d,hd,D⟩ := local_bound (regFlux_cont s) ((tame_nat.cont s).div_const 2)
  obtain ⟨e,he,E⟩ := large_bound hs
  let C := max e (max b d)
  have ec : e ≤ C := le_max_left _ _
  have hc := he.trans ec
  have hc' : 0 ≤ C := by linarith
  refine ⟨C, hc, fun a t x ha ht hx => ?_⟩
  have hp := mul_pos (ha.trans_le ht) hx
  rcases le_total 1 (t*x) with h | h
  · have hC : e ≤ C * lg a * lg x := ec.trans
      ((le_mul_of_one_le_right hc' (lg_ge a)).trans
        (le_mul_of_one_le_right (mul_nonneg hc' (lg_pos a).le) (lg_ge x)))
    exact ⟨(E _ h).1.trans hC, (E _ h).2.trans
      (mul_le_mul_of_nonneg_right hC (by positivity))⟩
  · have hC : C * lg (t*x) ≤ C * lg a * lg x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (lg_small ha ht hx h) hc'
    rw [(decompose s hp).1, (decompose s hp).2]
    have ht' : t*x ∈ Icc (0:ℝ) 1 := ⟨hp.le, h⟩
    constructor
    · exact (B _ ht').trans ((mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) (lg_pos _).le).trans hC)
    · refine (D _ ht').trans ?_
      apply le_trans _ (le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg hc' (lg_pos a).le) (lg_pos x).le) (by simp))
      exact (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
        (lg_pos _).le).trans hC

lemma input_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ, 0 < t → 0 < x →
      |besselInput (t*x)| ≤ C * lg t * lg x := by
  obtain ⟨c,hc,Hc⟩ := estimates (s := 1) (Or.inl rfl)
  obtain ⟨d,hd,Hd⟩ := estimates (s := -1) (Or.inr rfl)
  refine ⟨4/π*(c+d), mul_pos (by positivity) (by linarith), fun t x ht hx => ?_⟩
  rw [input_eq, abs_mul, abs_of_pos (show (0:ℝ) < 4/π by positivity), mul_assoc (4/π),
    mul_assoc (4/π), mul_assoc (c+d), add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [mul_assoc] using (abs_add_le _ _).trans
    (add_le_add (Hc t t x ht le_rfl hx).1 (Hd t t x ht le_rfl hx).1)

/-! ## Derivatives in the scale parameter -/

/-- Derivatives with respect to scale, via the differential equation.
The estimates will hold uniformly on every positive half-line. -/
def jet (s : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => wave s (t*x)
  | 1, t, x => flux s (t*x) / t
  | n+2, t, x => (4*s*x * jet s n t x - (n+1:ℝ) * jet s (n+1) t x) / t

lemma jet_cont (s : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (jet s n t) (Ioi 0) := by
  have hm : MapsTo (fun x => t*x) (Ioi 0) (Ioi 0) := fun _ hx => mul_pos ht hx
  induction n using Nat.twoStepInduction with
  | zero => exact (wave_cont s).comp (by fun_prop) hm
  | one => exact ((flux_cont s).comp (by fun_prop) hm).div_const t
  | more n ih jh =>
    simp only [show jet s (n + 2) t = fun x =>
      (4*s*x * jet s n t x - (n+1:ℝ) * jet s (n+1) t x) / t by funext x; rw [jet]]
    fun_prop

lemma jet_deriv (s : ℝ) (n : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun b => jet s n b x) (jet s (n+1) t x) t := by
  have hw := (dwave s (mul_pos ht hx)).comp t ((hasDerivAt_id' t).mul_const x)
  have hf := (dflux s (mul_pos ht hx)).comp t ((hasDerivAt_id' t).mul_const x)
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [jet]
    convert! hw using 1
    field_simp
  | one =>
    simp only [jet]
    convert! hf.div (hasDerivAt_id' t) ht.ne' using 1
    simp only [Function.comp_apply, Nat.cast_zero]
    field_simp
    ring
  | more n ih jh =>
    rw [show n+2+1 = n+1+2 by omega, jet, Nat.cast_succ]
    simp only [jet]
    convert! ((ih.const_mul (4*s*x)).sub (jh.const_mul (n+1:ℝ))).div
      (hasDerivAt_id' t) ht.ne' using 1
    simp only [jet, Pi.sub_apply]
    field_simp
    ring

lemma jet_step {s t x D A : ℝ} (hs : SignOK s) (ht : 0 < t) (hx : 0 < x)
    (hD : 0 ≤ D) (hA : 1 ≤ A) (htA : 8 ≤ t*A) (n : ℕ)
    (hi : |jet s n t x| ≤ D * (A * (n + √x)) ^ n)
    (hj : |jet s (n+1) t x| ≤ D * (A * (↑(n+1 : ℕ) + √x)) ^ (n+1)) :
    |jet s (n+2) t x| ≤ D * (A * (↑(n+2 : ℕ) + √x)) ^ (n+2) := by
  let r := (↑(n+2 : ℕ) + √x)
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : 0 ≤ A := by linarith
  have hrn : n+1 ≤ r := by unfold r; push_cast; linarith [sqrt_nonneg x]
  have hrx : x ≤ r^2 := by
    exact (sq_sqrt hx.le).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (by unfold r; simp; positivity) _)
  have hA' : r ≤ A*r := le_mul_of_one_le_left hr hA
  have hx' : x ≤ r*(A*r) := by
    rw [sq] at hrx
    exact hrx.trans (mul_le_mul_of_nonneg_left hA' hr)
  have hmain : 4*x + (n+1:ℝ) * (A*r) ≤ t * (A*r)^2 := by
    have hh := mul_le_mul_of_nonneg_right htA (mul_nonneg hr (mul_nonneg ha hr))
    nlinarith only [hh, hx', hx, mul_le_mul_of_nonneg_right hrn (mul_nonneg ha hr)]
  have bound (k : ℕ) (hk : k ≤ n+2) (h : |jet s k t x| ≤ D * (A * (k + √x)) ^ k) :
      |jet s k t x| ≤ D * (A*r) ^ k :=
    h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast hk) _) ha) _) hD)
  have hk := bound n (by omega) hi
  have hk' := bound (n+1) (by omega) hj
  have he : |4*s*x| = 4*x := by rcases hs with rfl | rfl <;> simp [abs_of_pos hx,abs_mul]
  rw [jet, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul (n+1:ℝ), he, abs_of_pos (show 0 < (n+1:ℝ) by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity))
    (mul_le_mul_of_nonneg_left hk' (by positivity))).trans ?_
  change _ ≤ D * (A*r)^(n+2) * t
  rw [pow_add (A*r) n 2, pow_succ (A*r) n]
  linarith only [mul_le_mul_of_nonneg_right hmain (show 0 ≤ D * (A*r)^n by positivity)]

lemma jet_bound {s a : ℝ} (hs : SignOK s) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t x : ℝ, a ≤ t → 0 < x →
      |jet s n t x| ≤ C * lg x * ((8 + 8/a) * (n + √x)) ^ n := by
  obtain ⟨c,hc,Hc⟩ := estimates hs
  refine ⟨c * lg a, mul_pos (by linarith) (lg_pos _), fun n t x ht hx => ?_⟩
  have hp := ha.trans_le ht
  have hD : 0 ≤ c * lg a * lg x :=
    mul_nonneg (mul_nonneg (by linarith) (lg_pos _).le) (lg_pos _).le
  let A := 8 + 8/a
  have hA : 1 ≤ A := by unfold A; linarith [show 0 < 8/a by positivity]
  have htA : 8 + t ≤ t*A := by
    have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ 8/a by positivity)
    have he : a*(8/a) = 8 := by field_simp
    unfold A
    linarith
  induction n using Nat.twoStepInduction with
  | zero => simpa [jet] using (Hc a t x ha ht hx).1
  | one =>
    rw [jet, abs_div, abs_of_pos hp, div_le_iff₀ hp, pow_one, Nat.cast_one, mul_assoc]
    refine (Hc a t x ha ht hx).2.trans ?_
    change c * lg a * lg x * (1 + √(t*x)) ≤ c * lg a * lg x * (A * (1+√x) * t)
    apply mul_le_mul_of_nonneg_left _ hD
    rw [sqrt_mul hp.le]
    have hs' : √t ≤ t*A := by nlinarith [sq_nonneg (√t-1), sq_sqrt hp.le]
    linarith [mul_le_mul_of_nonneg_right hs' (sqrt_nonneg x)]
  | more n ih jh =>
    exact jet_step hs hp hx hD hA (show 8 ≤ t*A by linarith) n ih jh

lemma factorial_bound {A η x : ℝ} (hA : 0 < A) (hη : 0 < η) (hx : 0 < x) (n : ℕ) :
    (A * (n + √x))^n ≤ (A * exp η / η)^n * (n.factorial : ℝ) * exp (η*√x) := by
  have h := Real.pow_div_factorial_le_exp (η * (n + √x)) (by positivity) n
  rw [mul_pow, mul_add, mul_comm η (n : ℝ), exp_add, exp_nat_mul, div_le_iff₀ (by positivity)] at h
  rw [div_pow, mul_pow, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hA.le n)]

def derivInput (n : ℕ) (t x : ℝ) := 4/π * (jet 1 n t x + jet (-1) n t x)

lemma derivInput_zero (t x : ℝ) : derivInput 0 t x = besselInput (t*x) := by
  rw [derivInput, input_eq, jet, jet]

lemma derivInput_cont (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (derivInput n t) (Ioi 0) :=
  continuousOn_const.mul ((jet_cont 1 n ht).add (jet_cont (-1) n ht))

lemma derivInput_deriv (n : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun b => derivInput n b x) (derivInput (n+1) t x) t :=
  ((jet_deriv 1 n ht hx).add (jet_deriv (-1) n ht hx)).const_mul (4/π)

def fact (B : ℝ) (n : ℕ) := B ^ n * (n.factorial : ℝ)

lemma fact_pos {B : ℝ} (hb : 0 < B) (n : ℕ) : 0 < fact B n := by
  unfold fact
  positivity

lemma derivInput_bound {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n : ℕ, ∀ t x : ℝ, a ≤ t → 0 < x →
      |derivInput n t x| ≤ C * fact B n * (lg x ^ 2 * exp (η * √x)) := by
  obtain ⟨c,hc,Hc⟩ := jet_bound (s := 1) (Or.inl rfl) ha
  obtain ⟨d,hd,Hd⟩ := jet_bound (s := -1) (Or.inr rfl) ha
  let A := 8 + 8/a
  have hA : 0 < A := by unfold A; positivity
  let B := A * exp η / η
  have hb : 0 < B := by unfold B; positivity
  refine ⟨4/π * (c+d), B, by positivity, hb, fun n t x ht hx => ?_⟩
  rw [derivInput, abs_mul, abs_of_pos (show (0:ℝ) < 4/π by positivity)]
  have h := (abs_add_le _ _).trans (add_le_add (Hc n t x ht hx) (Hd n t x ht hx))
  rw [← add_mul, ← add_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hl : lg x ≤ lg x ^ 2 := by nlinarith [lg_ge x]
  have he := mul_le_mul hl (factorial_bound hA hη hx n) (by positivity) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 4/π*(c+d) by positivity)
  unfold fact
  unfold B A at *
  linarith only [hh]

/-! ## Differentiating the integral -/

section

def major (h : ℝ → ℝ) (η x : ℝ) := h x * (lg x)^2 * exp (η*√x)

structure Admissible (h : ℝ → ℝ) (η : ℝ) : Prop where
  cont : ContinuousOn h (Ioi 0)
  pos : ∀ x, 0 < x → 0 < h x
  rate : 0 < η
  integ : Integrable (major h η) (volume.restrict (Ioi 0))

def transform (h : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ x in Ioi (0:ℝ), h x * derivInput n t x

lemma transform_zero (h : ℝ → ℝ) (t : ℝ) :
    transform h 0 t = ∫ x in Ioi (0:ℝ), h x * besselInput (t*x) := by
  simp only [transform, derivInput_zero]

variable {h : ℝ → ℝ} {η : ℝ}

lemma aep : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 < x :=
  ae_restrict_mem measurableSet_Ioi

lemma Admissible.integralBound (hh : Admissible h η) {f : ℝ → ℝ} {D : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hf : ∀ x, 0 < x → ‖f x‖ ≤ D * major h η x) :
    IntegrableOn f (Ioi 0) ∧ |∫ x in Ioi 0, f x| ≤ D * ∫ x in Ioi 0, major h η x := by
  have ha := aep.mono hf
  refine ⟨(hh.integ.const_mul D).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ha, ?_⟩
  simpa only [integral_const_mul, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le (hh.integ.const_mul D) ha

lemma Admissible.dominate (hh : Admissible h η) {a : ℝ} (ha : 0 < a) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n : ℕ, ∀ t x : ℝ, a ≤ t → 0 < x →
      ‖h x * derivInput n t x‖ ≤ C * fact B n * major h η x := by
  obtain ⟨C,B,hc,hb,H⟩ := derivInput_bound ha hh.rate
  refine ⟨C,B,hc,hb,fun n t x ht hx => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hh.pos x hx)]
  refine (mul_le_mul_of_nonneg_left (H n t x ht hx) (hh.pos x hx).le).trans_eq ?_
  unfold major
  ring

lemma Admissible.tr_bound (hh : Admissible h η) {a : ℝ} (ha : 0 < a) :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 < B ∧ ∀ n : ℕ, ∀ t : ℝ, a ≤ t →
      |transform h n t| ≤ D * fact B n := by
  obtain ⟨C,B,hc,hb,H⟩ := hh.dominate ha
  let V := ∫ x in Ioi 0, major h η x
  refine ⟨C*|V|,B,by positivity,hb,fun n t ht => ?_⟩
  have hi := hh.integralBound
    (hh.cont.mul (derivInput_cont n (ha.trans_le ht))) (fun x hx => H n t x ht hx)
  apply hi.2.trans
  rw [mul_right_comm C |V|]
  exact mul_le_mul_of_nonneg_left (le_abs_self V) (mul_nonneg hc.le (fact_pos hb n).le)

end

lemma Admissible.tr_deriv {h : ℝ → ℝ} {η t : ℝ} (hh : Admissible h η) (n : ℕ)
    (ht : 0 < t) : HasDerivAt (transform h n) (transform h (n+1) t) t := by
  obtain ⟨C,B,hc,hb,H⟩ := hh.dominate (half_pos ht)
  have hi := (hh.integralBound (hh.cont.mul (derivInput_cont n ht))
    (fun x hx => H n t x (half_le_self ht.le) hx)).1
  let F (m : ℕ) (b x : ℝ) := h x * derivInput m b x
  have hm (m : ℕ) {b : ℝ} (hb' : 0 < b) :
      AEStronglyMeasurable (F m b) (volume.restrict (Ioi 0)) :=
    (hh.cont.mul (derivInput_cont m hb')).aestronglyMeasurable measurableSet_Ioi
  have hs : Ioi (t/2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F n) (F' := F (n+1)) hs
    ((eventually_gt_nhds ht).mono (fun _ hu => hm _ hu)) hi (hm _ ht) ?_
    (hh.integ.const_mul (C * fact B (n+1))) ?_).2
  · filter_upwards [aep] with x hx
    exact fun b hb' => H _ b x (le_of_lt hb') hx
  · filter_upwards [aep] with x hx
    exact fun b hb' => (derivInput_deriv n (lt_trans (half_pos ht) hb') hx).const_mul (h x)

lemma tr_eventually_zero {f : ℕ → ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : ∀ n, ∀ x : ℝ, 0 < x → HasDerivAt (f n) (f (n+1) x) x)
    (hz : ∀ x : ℝ, b < x → f 0 x = 0) (n : ℕ) (x : ℝ) (hx : b < x) : f n x = 0 := by
  induction n generalizing x with
  | zero => exact hz x hx
  | succ n ih =>
    apply (hd n x (hb.trans hx)).unique
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono (fun y hy => ih y hy))

/-! ## Propagation of vanishing -/

/-- A one-sided Taylor bound. Compare a function and its negative
with a decreasing barrier, integrating from the right endpoint. -/
lemma from_right {f r f' r' : ℝ → ℝ} {x c : ℝ} (hx : x ≤ c)
    (hf : ∀ y ∈ Icc x c, HasDerivAt f (f' y) y)
    (hr : ∀ y ∈ Icc x c, HasDerivAt r (r' y) y)
    (hb : ∀ y ∈ Icc x c, |f' y| ≤ - r' y)
    (hf0 : f c = 0) (hr0 : r c = 0) : |f x| ≤ r x := by
  rcases hx.eq_or_lt with h | h
  · simp [h, hf0, hr0]
  have aux (g g' : ℝ → ℝ) (hd : ∀ y ∈ Icc x c, HasDerivAt g (g' y) y)
      (hp : ∀ y ∈ Icc x c, 0 ≤ g' y) : g x ≤ g c := by
    obtain ⟨z,hz,H⟩ := exists_hasDerivAt_eq_slope g g' h
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => hd y (Ioo_subset_Icc_self hy))
    have hz' := hp z (Ioo_subset_Icc_self hz)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at H
    linarith [mul_nonneg hz' (sub_nonneg.mpr h.le)]
  have h₁ := aux (fun y => f y - r y) (fun y => f' y - r' y)
    (fun y hy => (hf y hy).sub (hr y hy))
    (fun y hy => by linarith [(abs_le.mp (hb y hy)).1])
  have h₂ := aux (fun y => -(f y) - r y) (fun y => -f' y - r' y)
    (fun y hy => (hf y hy).neg.sub (hr y hy))
    (fun y hy => by linarith [(abs_le.mp (hb y hy)).2])
  rw [abs_le]
  constructor <;> linarith

lemma barrier_deriv (A c y : ℝ) (k : ℕ) :
    HasDerivAt (fun z => A * ((c-z)^(k+1) / ((k+1).factorial:ℝ)))
      (-(A * ((c-y)^k / (k.factorial:ℝ)))) y := by
  convert! ((((hasDerivAt_id' y).const_sub c).pow (k+1)).div_const
    ((k+1).factorial:ℝ)).const_mul A using 1
  simp only [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

section

variable {f : ℕ → ℝ → ℝ} {D B a c : ℝ}

lemma vanishing_bound (ha : 0 < a)
    (hd : ∀ n, ∀ x : ℝ, 0 < x → HasDerivAt (f n) (f (n+1) x) x)
    (hb : ∀ n, ∀ t : ℝ, a ≤ t → |f n t| ≤ D * fact B n)
    (hz : ∀ n, f n c = 0) (k n : ℕ) (x : ℝ) (hx : x ∈ Icc a c) :
    |f n x| ≤ D * fact B (n+k) * ((c-x)^k / (k.factorial:ℝ)) := by
  induction k generalizing n x with
  | zero => simpa using hb n x hx.1
  | succ k ih =>
    refine from_right (f := f n) (f' := f (n+1)) hx.2
      (fun y hy => hd n y (ha.trans_le (hx.1.trans hy.1)))
      (fun y _ => barrier_deriv (D * fact B (n+(k+1))) c y k) ?_ (hz n) (by simp)
    intro y hy
    simpa only [neg_neg, show n+(k+1) = n+1+k by omega] using
      ih (n+1) y ⟨hx.1.trans hy.1,hy.2⟩

lemma vanish_near (ha : 0 < a) (hB : 0 < B)
    (hd : ∀ n, ∀ x : ℝ, 0 < x → HasDerivAt (f n) (f (n+1) x) x)
    (hb : ∀ n, ∀ t : ℝ, a ≤ t → |f n t| ≤ D * fact B n)
    (hz : ∀ n, f n c = 0) (x : ℝ) (hx : x ∈ Icc a c)
    (hs : B*(c-x) < 1) : f 0 x = 0 := by
  have h : Tendsto (fun k : ℕ => D * (B*(c-x))^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hB.le (sub_nonneg.mpr hx.2)) hs).const_mul D
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto h
  refine Eventually.of_forall fun k => (vanishing_bound ha hd hb hz k 0 x hx).trans_eq ?_
  rw [zero_add,fact,mul_pow]
  field_simp

end

lemma vanish_everywhere {f : ℕ → ℝ → ℝ}
    (hd : ∀ n, ∀ x : ℝ, 0 < x → HasDerivAt (f n) (f (n+1) x) x)
    (hb : ∀ a : ℝ, 0 < a → ∃ D B : ℝ, 0 ≤ D ∧ 0 < B ∧
      ∀ n : ℕ, ∀ t : ℝ, a ≤ t → |f n t| ≤ D * fact B n)
    {b : ℝ} (hz : ∀ x : ℝ, b < x → f 0 x = 0) {t : ℝ} (ht : 0 < t) : f 0 t = 0 := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  obtain ⟨D,B,_,hB,H⟩ := hb a ha
  let δ := 1 / (2*B)
  have hp : 0 < δ := by unfold δ; positivity
  have he : B*δ = 1/2 := by unfold δ; field_simp
  have h (n : ℕ) : ∀ x : ℝ, max a (b - n*δ) < x → f 0 x = 0 := by
    induction n with
    | zero =>
      intro x hx
      exact hz x (by simpa using (max_lt_iff.mp hx).2)
    | succ n ih =>
      intro x hx
      obtain ⟨hx',hx''⟩ := max_lt_iff.mp hx
      rw [Nat.cast_succ] at hx''
      have hc : max a (b - n*δ) < x+δ := max_lt_iff.mpr ⟨by linarith, by linarith⟩
      exact vanish_near ha hB hd H (fun m =>
        tr_eventually_zero (ha.trans_le (le_max_left _ _)) hd ih m _ hc)
        x ⟨hx'.le, by linarith⟩ (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-t)/δ)
  rw [div_lt_iff₀ hp] at hn
  exact h n t (max_lt_iff.mpr ⟨half_lt_self ht, by linarith⟩)

/-! ## The logarithmic obstruction -/

lemma wave_limit (s : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => wave s (exp (-t)*x) / t) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun t : ℝ => exp (-t)*x) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const x
  have hi : Tendsto (fun t : ℝ => I s (exp (-t)*x)) atTop (𝓝 1) := by
    simpa [I,series_zero, Function.comp_def] using
      (tame_one.cont s).continuousAt.tendsto.comp (show Tendsto _ _ (𝓝 (0:ℝ)) from h)
  have hr := ((regular_cont s).continuousAt.tendsto.comp h).div_atTop tendsto_id
  have hl : Tendsto (fun t : ℝ => log (exp (-t)*x) / t) atTop (𝓝 (-1)) := by
    have hl' : Tendsto (fun t : ℝ => -1 + log x / t) atTop (𝓝 (-1)) := by
      simpa using ((tendsto_const_nhds (x := log x)).div_atTop
        (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)).const_add (-1)
    apply hl'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [log_mul (by positivity) hx.ne', log_exp]
    field_simp
  have he : (1:ℝ)/2 = 0 - (-1)*(1/2) := by norm_num
  rw [he]
  apply (hr.sub (hl.mul (hi.div_const 2))).congr'
  filter_upwards with t
  simp only [Function.comp_apply, id_eq, (decompose s (mul_pos (exp_pos (-t)) hx)).1]
  ring

lemma input_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => besselInput (exp (-t)*x) / t) atTop (𝓝 (4/π)) := by
  have h := ((wave_limit 1 hx).add (wave_limit (-1) hx)).const_mul (4/π)
  rw [show (1:ℝ)/2+1/2 = 1 by norm_num, mul_one] at h
  apply h.congr'
  filter_upwards with t
  rw [input_eq]
  ring

section

def TestFn (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Ioi 0) ∧ ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → |g x| ≤ d * lg x

lemma test_input {t : ℝ} (ht : 0 < t) : TestFn (fun x => besselInput (t*x)) := by
  obtain ⟨C,hC,H⟩ := input_bound
  refine ⟨input_cont.comp (f := fun x => t*x) (by fun_prop) (fun x hx => mul_pos ht hx),
    C * lg t, mul_pos hC (lg_pos _), fun x hx => H t x ht hx⟩

lemma test_one : TestFn (fun _ => 1) :=
  ⟨continuousOn_const, 1, one_pos, fun x _ => by simpa using lg_ge x⟩

variable {h g f : ℝ → ℝ} {η : ℝ}

lemma Admissible.product_bound (hh : Admissible h η) {c d u v x : ℝ}
    (hx : 0 < x) (hu : |u| ≤ c * lg x) (hv : |v| ≤ d * lg x) :
    ‖h x * u * v‖ ≤ c*d * major h η x := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hh.pos x hx)]
  have he : 1 ≤ exp (η*√x) := one_le_exp_iff.mpr (mul_nonneg hh.rate.le (sqrt_nonneg _))
  have hp := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [mul_assoc (h x)]
  refine (mul_le_mul_of_nonneg_left hp (hh.pos x hx).le).trans ?_
  refine (le_mul_of_one_le_right (mul_nonneg (hh.pos x hx).le
    (mul_nonneg ((abs_nonneg _).trans hu) ((abs_nonneg _).trans hv))) he).trans_eq ?_
  unfold major
  ring

lemma Admissible.product (hh : Admissible h η) (hf : TestFn f) (hg : TestFn g) :
    IntegrableOn (fun x => h x * f x * g x) (Ioi 0) := by
  obtain ⟨hc,c,_,C⟩ := hf
  obtain ⟨hd,d,_,D⟩ := hg
  exact (hh.integralBound ((hh.cont.mul hc).mul hd)
    (fun x hx => hh.product_bound hx (C x hx) (D x hx))).1

lemma Admissible.positive (hh : Admissible h η) : 0 < ∫ x in Ioi 0, h x := by
  have hi : IntegrableOn h (Ioi 0) := by simpa using hh.product test_one test_one
  rw [setIntegral_pos_iff_support_of_nonneg_ae (aep.mono (fun x hx => (hh.pos x hx).le)) hi]
  have hu : support h ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr (fun x hx => (hh.pos x hx).ne')
  rw [hu, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

end

lemma input_scaled_bound :
    ∃ C : ℝ, ∀ t x : ℝ, 1 ≤ t → 0 < x →
      |besselInput (exp (-t)*x) / t| ≤ C * lg x := by
  obtain ⟨c,hc,H⟩ := input_bound
  refine ⟨2*c,fun t x ht hx => ?_⟩
  have hp : 0 < t := by linarith
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply (H _ x (exp_pos _) hx).trans
  rw [show lg (exp (-t)) = 1+t by rw [lg, log_exp, abs_neg, abs_of_pos hp]]
  linarith [mul_le_mul_of_nonneg_right ht (mul_nonneg hc.le (lg_pos x).le)]

lemma Admissible.scaling {h g : ℝ → ℝ} {η : ℝ} (hh : Admissible h η) (hg : TestFn g) :
    Tendsto (fun t : ℝ => (∫ x in Ioi 0, h x * besselInput (exp (-t)*x) * g x) / t)
      atTop (𝓝 (4/π * ∫ x in Ioi 0, h x * g x)) := by
  obtain ⟨hc,d,_,D⟩ := hg
  obtain ⟨c,C⟩ := input_scaled_bound
  let F (t x : ℝ) := h x * (besselInput (exp (-t)*x) / t) * g x
  have H : Tendsto (fun t => ∫ x in Ioi 0, F t x) atTop
      (𝓝 (∫ x in Ioi 0, 4/π * (h x * g x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F)
      (fun x => c*d * major h η x) ?_ ?_ (hh.integ.const_mul (c*d)) ?_
    · refine Eventually.of_forall fun t => ?_
      exact ((hh.cont.mul ((test_input (exp_pos (-t))).1.div_const t)).mul hc).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact aep.mono fun x hx => hh.product_bound hx (C t x ht hx) (D x hx)
    · filter_upwards [aep] with x hx
      rw [show 4/π * (h x * g x) = h x * (4/π) * g x by ring]
      exact ((input_limit hx).const_mul (h x)).mul_const (g x)
  rw [integral_const_mul] at H
  apply H.congr'
  filter_upwards with t
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by unfold F; ring)

section

variable {h : ℝ → ℝ} {η : ℝ}

lemma Admissible.nonvanish (hh : Admissible h η) (b : ℝ) :
    ∃ t : ℝ, b < t ∧ transform h 0 t ≠ 0 := by
  by_contra! H
  have hz : ∀ t : ℝ, 0 < t → transform h 0 t = 0 :=
    fun _ ht => vanish_everywhere (f := transform h) (fun n _ => hh.tr_deriv n)
      (fun _ => hh.tr_bound) H ht
  have ht := hh.scaling test_one
  simp only [mul_one, ← transform_zero] at ht
  have he : 4/π * (∫ x in Ioi 0, h x) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    exact Eventually.of_forall (fun t => by simp only [hz _ (exp_pos _), zero_div])
  exact (mul_pos (show (0:ℝ) < 4/π by positivity) hh.positive).ne' he

lemma Admissible.unbounded (hh : Admissible h η) (R M : ℝ) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ R < |√α - √β| ∧ M < |weightedKernel h α β| := by
  obtain ⟨β,hβ,H⟩ := hh.nonvanish ((R+1)^2)
  have hp := lt_of_le_of_lt (sq_nonneg _) hβ
  have hs := lt_sqrt_of_sq_lt hβ
  rw [transform_zero] at H
  have hn := mul_ne_zero (show (4:ℝ)/π ≠ 0 by positivity) H
  have hl := (hh.scaling (test_input hp)).abs.pos_mul_atTop (abs_pos.mpr hn) tendsto_id
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and (hl.eventually
    (eventually_gt_atTop M))).exists
  have he : √(exp (-t)) ≤ 1 := sqrt_le_one.mpr (exp_le_one_iff.mpr (by linarith))
  refine ⟨exp (-t), β, exp_pos _, hp, ?_, ?_⟩
  · linarith [neg_le_abs (√(exp (-t)) - √β)]
  · change M < |weightedKernel h (exp (-t)) β / t| * t at ht'
    rwa [abs_div, abs_of_pos ht, div_mul_cancel₀ _ ht.ne'] at ht'

end

/-! ## Decay of the smooth weight at both ends -/

/-- A common majorant for polynomial factors at both ends of the interval. -/
def size (x : ℝ) := 1 + x + 1/x
def tail (x : ℝ) := exp (-(x/4 + x⁻¹/4))

lemma size_ge {x : ℝ} (hx : 0 < x) : 1 ≤ size x := by
  unfold size
  linarith [show 0 < 1/x by positivity]

lemma sqrt_size {x : ℝ} (hx : 0 < x) : 1 + √x ≤ 2 * size x := by
  unfold size
  nlinarith [sq_nonneg (√x-1), sq_sqrt hx.le, show 0 < 1/x by positivity]

lemma lg_size {x : ℝ} (hx : 0 < x) : lg x ≤ size x := by
  have ha := log_le_sub_one_of_pos hx
  have hb := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hb
  unfold lg size
  rw [one_div]
  have : |log x| ≤ x + x⁻¹ := abs_le.mpr (by
    have := inv_pos.mpr hx
    constructor <;> linarith)
  linarith

lemma tail_top : Tendsto tail atTop (𝓝 0) := by
  apply tendsto_exp_neg_atTop_nhds_zero.comp (f := fun x : ℝ => x/4+x⁻¹/4)
  apply tendsto_atTop_mono' atTop _ (tendsto_id.atTop_div_const (show (0:ℝ) < 4 by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [id_eq]
  exact le_add_of_nonneg_right (by positivity)

lemma tail_zero : Tendsto tail (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_exp_neg_atTop_nhds_zero.comp (f := fun x : ℝ => x/4+x⁻¹/4)
  apply tendsto_atTop_mono' _ _ ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_div_const
    (show (0:ℝ) < 4 by norm_num))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact le_add_of_nonneg_left (div_nonneg (le_of_lt hx) (by norm_num))

lemma tail_int : Integrable tail (volume.restrict (Ioi 0)) := by
  have h : ContinuousOn tail (Ioi 0) := by
    unfold tail
    fun_prop (disch := intro x hx; first | exact ne_of_gt hx | norm_num)
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (show -(1:ℝ)/4 < 0 by norm_num) 0)
    (h.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [aep] with x hx
  rw [Real.norm_eq_abs, tail, abs_of_pos (exp_pos _), exp_le_exp]
  linarith [inv_pos.mpr hx]

open scoped ContDiff

lemma weight_pos (x : ℝ) : 0 < smoothWeight x := exp_pos _

lemma weight_smooth : ContDiffOn ℝ ∞ smoothWeight (Ioi 0) := by
  unfold smoothWeight
  fun_prop (disch := intro x hx; exact ne_of_gt hx)

def allowance (n : ℕ) := 4^n * (n.factorial:ℝ) * exp 1
lemma allowance_pos (n : ℕ) : 0 < allowance n := by unfold allowance; positivity

lemma weight_size (n : ℕ) {x : ℝ} (hx : 0 < x) :
    smoothWeight x * size x ^ n * exp (√x) ≤ allowance n * tail x := by
  have hz := one_pos.trans_le (size_ge hx)
  have h : size x ^ n ≤ 4^n * (n.factorial:ℝ) * exp (size x / 4) := by
    have hw := pow_div_factorial_le_exp (size x / 4) (by positivity) n
    rw [div_pow] at hw
    field_simp at hw
    linarith
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (weight_pos _).le) (exp_pos _).le).trans ?_
  have he : -x-1/x + size x/4 + √x ≤ 1 + -(x/4+x⁻¹/4) := by
    unfold size
    rw [one_div]
    nlinarith [sq_nonneg (√x-1), sq_sqrt hx.le, inv_pos.mpr hx]
  have hh := exp_le_exp.mpr he
  rw [exp_add, exp_add, exp_add] at hh
  unfold smoothWeight allowance tail
  linarith only [mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ 4^n * (n.factorial:ℝ) by positivity)]

lemma basic_size (n : ℕ) {x : ℝ} (hx : 0 < x) :
    smoothWeight x * size x ^ n ≤ allowance n * tail x :=
  (le_mul_of_one_le_right (mul_nonneg (weight_pos _).le
    (pow_nonneg (one_pos.trans_le (size_ge hx)).le n))
    (one_le_exp_iff.mpr (sqrt_nonneg x))).trans (weight_size n hx)

lemma weight_moment : weightedIntegrable smoothWeight := by
  refine ⟨1, one_pos, ?_⟩
  change IntegrableOn (major smoothWeight 1) (Ioi 0)
  have h : ContinuousOn (major smoothWeight 1) (Ioi 0) := by
    have h := weight_smooth.continuousOn
    unfold major lg
    fun_prop (disch := intro x hx; exact ne_of_gt hx)
  refine (tail_int.const_mul (allowance 2)).mono'
    (h.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [aep] with x hx
  have hp := weight_pos x
  rw [Real.norm_eq_abs, major, one_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (lg_pos x).le (lg_size hx) _) hp.le)
    (exp_pos _).le).trans (weight_size 2 hx)

/-! ## An invariant class of test factors -/

section

/-- Test factors used by the integrations by parts. All derivatives of a
Laurent polynomial times the chosen weight are again of this form. -/
inductive Laurent : (ℝ → ℝ) → Prop
  | const (c : ℝ) : Laurent (fun _ => c)
  | coord : Laurent (fun x => x)
  | recip : Laurent (fun x => x⁻¹)
  | add {q r : ℝ → ℝ} : Laurent q → Laurent r → Laurent (fun x => q x + r x)
  | mul {q r : ℝ → ℝ} : Laurent q → Laurent r → Laurent (fun x => q x * r x)

variable {q : ℝ → ℝ}

lemma Laurent.derived (h : Laurent q) :
    ∃ r, Laurent r ∧ ∀ x : ℝ, 0 < x → HasDerivAt q (r x) x := by
  induction h with
  | const c => exact ⟨_, .const 0, fun x _ => hasDerivAt_const x c⟩
  | coord => exact ⟨_, .const 1, fun x _ => hasDerivAt_id' x⟩
  | recip =>
    refine ⟨_, .mul (.const (-1)) (.mul .recip .recip), fun x hx => ?_⟩
    convert! (hasDerivAt_id' x).inv hx.ne' using 1
    ring
  | add _ _ h k =>
    obtain ⟨_,hr,Hr⟩ := h
    obtain ⟨_,hs,Hs⟩ := k
    exact ⟨_, .add hr hs, fun x hx => (Hr x hx).add (Hs x hx)⟩
  | mul h k a b =>
    obtain ⟨_,hr,Hr⟩ := a
    obtain ⟨_,hs,Hs⟩ := b
    exact ⟨_, .add (.mul hr k) (.mul h hs), fun x hx => (Hr x hx).mul (Hs x hx)⟩

lemma Laurent.cont (h : Laurent q) : ContinuousOn q (Ioi 0) := by
  obtain ⟨_,_,H⟩ := h.derived
  exact fun x hx => (H x hx).continuousAt.continuousWithinAt

lemma weight_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt smoothWeight (smoothWeight x * (-1 + x⁻¹ * x⁻¹)) x := by
  unfold smoothWeight
  convert! ((hasDerivAt_id' x).neg.sub
    ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne')).exp using 1
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
  ring

lemma Laurent.byParts (h : Laurent q) :
    ∃ r, Laurent r ∧ ∀ x : ℝ, 0 < x →
      HasDerivAt (fun z => smoothWeight z * q z) (smoothWeight x * r x) x := by
  obtain ⟨d,hd,Hd⟩ := h.derived
  refine ⟨_, .add (.mul (.add (.const (-1)) (.mul .recip .recip)) h) hd, fun x hx => ?_⟩
  convert! (weight_deriv hx).mul (Hd x hx) using 1
  ring

end

lemma Laurent.growth {q : ℝ → ℝ} (h : Laurent q) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ x : ℝ, 0 < x → |q x| ≤ C * size x ^ n := by
  induction h with
  | const c =>
    exact ⟨|c|+1,by positivity,0,fun _ _ => by simp⟩
  | coord =>
    refine ⟨1, one_pos, 1, fun x hx => ?_⟩
    rw [abs_of_pos hx, pow_one, one_mul, size]
    linarith [show 0 < 1/x by positivity]
  | recip =>
    refine ⟨1, one_pos, 1, fun x hx => ?_⟩
    rw [abs_of_pos (inv_pos.mpr hx), pow_one, one_mul, size, one_div]
    linarith
  | add _ _ a b =>
    obtain ⟨C,hC,m,H⟩ := a
    obtain ⟨D,hD,n,K⟩ := b
    refine ⟨C+D, by positivity, m+n, fun x hx => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((H _ hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (size_ge hx) (by omega)) hC.le))
      ((K _ hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (size_ge hx) (by omega)) hD.le)))
  | mul _ _ a b =>
    obtain ⟨C,hC,m,H⟩ := a
    obtain ⟨D,hD,n,K⟩ := b
    refine ⟨C*D, by positivity, m+n, fun x hx => ?_⟩
    have hp := one_pos.trans_le (size_ge hx)
    rw [abs_mul, pow_add, mul_mul_mul_comm C]
    exact mul_le_mul (H _ hx) (K _ hx) (abs_nonneg _) (by positivity)

/-! ## Justification of the integrations by parts -/

section

/-- Carry absolute integrability and the two boundary values along with
a definite integral. This makes the repeated use of the FTC explicit. -/
structure IntegralData (f : ℝ → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f (volume.restrict (Ioi 0))
  value : (∫ x in Ioi 0, f x) = a
  left : Tendsto f (𝓝[>] 0) (𝓝 0)
  right : Tendsto f atTop (𝓝 0)

namespace IntegralData

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma scale (h : IntegralData f a) (c : ℝ) : IntegralData (fun x => c * f x) (c*a) :=
  ⟨h.integrable.const_mul c, by rw [integral_const_mul, h.value],
    by simpa using h.left.const_mul c, by simpa using h.right.const_mul c⟩

lemma sub (h : IntegralData f a) (k : IntegralData g b) :
    IntegralData (fun x => f x - g x) (a-b) :=
  ⟨h.integrable.sub k.integrable, by rw [integral_sub h.integrable k.integrable,h.value,k.value],
    by simpa using h.left.sub k.left, by simpa using h.right.sub k.right⟩

lemma add (h : IntegralData f a) (k : IntegralData g b) :
    IntegralData (fun x => f x + g x) (a+b) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.integrable k.integrable,h.value,k.value],
    by simpa using h.left.add k.left, by simpa using h.right.add k.right⟩

lemma ftc (h : IntegralData f a) (k : IntegralData g b)
    (hd : ∀ x, 0 < x → HasDerivAt f (g x) x) : b = 0 := by
  have he := integral_Ioi_deriv_mul_eq_sub (u := f) (u' := g) (v := fun _ => (1 : ℝ))
    (v' := fun _ => (0:ℝ)) (a' := 0) (b' := 0) (a := 0)
    (fun x hx => hd x hx) (fun x _ => hasDerivAt_const x 1)
    (by simpa only [show (fun _ : ℝ => (1:ℝ)) = 1 by rfl,
      show (fun _ : ℝ => (0:ℝ)) = 0 by rfl, mul_one, mul_zero, add_zero, IntegrableOn] using k.integrable)
    (by simpa only [show (fun _ : ℝ => (1:ℝ)) = 1 by rfl, mul_one] using h.left)
    (by simpa only [show (fun _ : ℝ => (1:ℝ)) = 1 by rfl, mul_one] using h.right)
  simpa [k.value] using he

end IntegralData

end

section

def Controlled (u : ℝ → ℝ) (C : ℝ) : Prop :=
  ContinuousOn u (Ioi 0) ∧ ∀ x : ℝ, 0 < x → |u x| ≤ C * size x ^ 2

def density (q u v : ℝ → ℝ) (x : ℝ) := smoothWeight x * q x * u x * v x
def pairing (q u v : ℝ → ℝ) := ∫ x in Ioi 0, density q u v x

variable {q u v : ℝ → ℝ} {C D : ℝ}

lemma tail_vanish {f : ℝ → ℝ} {l : Filter ℝ}
    (he : ∀ᶠ x in l, 0 < x) (ht : Tendsto tail l (𝓝 0))
    (hf : ∀ x : ℝ, 0 < x → |f x| ≤ C * tail x) : Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (he.mono hf)
    (by simpa using ht.const_mul C)

lemma density_data {K : ℝ} (hc : ContinuousOn (density q u v) (Ioi 0))
    (hk : ∀ x : ℝ, 0 < x → |density q u v x| ≤ K * tail x) :
    IntegralData (density q u v) (pairing q u v) ∧
    |pairing q u v| ≤ K * ∫ x in Ioi 0, tail x := by
  have ha : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ‖density q u v x‖ ≤ K * tail x :=
    aep.mono fun x hx => by rw [Real.norm_eq_abs]; exact hk x hx
  refine ⟨⟨(tail_int.const_mul K).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ha, rfl,
    tail_vanish self_mem_nhdsWithin tail_zero hk,
    tail_vanish (eventually_gt_atTop _) tail_top hk⟩, ?_⟩
  simpa only [integral_const_mul, Real.norm_eq_abs, pairing] using
    norm_integral_le_of_norm_le (tail_int.const_mul K) ha

lemma density_bound {E : ℝ} {n : ℕ} (hc : 0 < C) (hd : 0 < D) (he : 0 < E)
    (hq : ∀ x : ℝ, 0 < x → |q x| ≤ E * size x ^ n)
    (hu : Controlled u C) (hv : Controlled v D) (x : ℝ) (hx : 0 < x) :
    |density q u v x| ≤ E * C * D * allowance (n+4) * tail x := by
  have hz := one_pos.trans_le (size_ge hx)
  rw [density, abs_mul, abs_mul, abs_mul, abs_of_pos (weight_pos x)]
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (hq x hx) (weight_pos x).le) (hu.2 x hx)
    (abs_nonneg _) (by have := weight_pos x; positivity)) (hv.2 x hx)
      (abs_nonneg _) (by have := weight_pos x; positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_left (basic_size (n+4) hx)
    (show 0 ≤ E*C*D by positivity)
  rw [pow_add] at h
  linarith only [h]

end

section

variable {q u v : ℝ → ℝ} {C D : ℝ}

lemma Laurent.uniform (hq : Laurent q) (hc : 0 < C) (hd : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v : ℝ → ℝ, Controlled u C → Controlled v D →
      IntegralData (density q u v) (pairing q u v) ∧ |pairing q u v| ≤ K := by
  obtain ⟨E,hE,n,H⟩ := hq.growth
  let K := E*C*D*allowance (n+4) * ∫ x in Ioi 0, tail x
  refine ⟨|K|+1,by positivity,fun f g hf hg => ?_⟩
  obtain ⟨hi,hb⟩ := density_data
    (((weight_smooth.continuousOn.mul hq.cont).mul hf.1).mul hg.1)
    (density_bound hc hd hE H hf hg)
  exact ⟨hi,hb.trans ((le_abs_self K).trans (by linarith))⟩

lemma Laurent.data (hq : Laurent q) (hc : 0 < C) (hd : 0 < D)
    (hu : Controlled u C) (hv : Controlled v D) :
    IntegralData (density q u v) (pairing q u v) := by
  obtain ⟨_,_,H⟩ := hq.uniform hc hd
  exact (H u v hu hv).1

end

/-! ## Normalized components -/

/-- Components 0 and 1 are a solution and its Euler derivative divided by p.
We will use p = 4(√α+√β). Applying the Euler derivative to a component
costs at most one factor p, apart from a fixed monomial in x. -/
def mon : Bool → ℝ → ℝ
  | false, _ => 1
  | true, x => x

lemma mon_laurent (i : Bool) : Laurent (mon i) := by
  cases i
  · exact .const 1
  · exact .coord

structure Osc (p C eigen : ℝ) where
  val : Bool → ℝ → ℝ
  rate : Bool → ℝ
  shift : Bool → ℝ
  controlled : ∀ i, Controlled (val i) C
  rate_le : ∀ i, |rate i| ≤ p
  shift_le : ∀ i, |shift i| ≤ p
  first : ∀ i x, 0 < x →
    HasDerivAt (val i) (rate i * mon i x * val (!i) x / x) x
  second : ∀ i x, 0 < x →
    HasDerivAt (fun z => rate i * mon i z * val (!i) z)
      (eigen * val i x + shift i * val false x) x

def component (s a p : ℝ) : Bool → ℝ → ℝ
  | false, x => wave s (a*x)
  | true, x => flux s (a*x) / p

def rateOf (s a p : ℝ) (i : Bool) : ℝ := if i then 4*s*a/p else p
def shiftOf (s a p : ℝ) (i : Bool) : ℝ := if i then 4*s*a/p else 0

lemma rate_bound {s a p : ℝ} (hs : SignOK s) (ha : 1 ≤ a) (hp : 4*√a ≤ p) :
    |4*s*a/p| ≤ p := by
  have ha' : 0 < a := by linarith
  have h : 0 < p := lt_of_lt_of_le (by positivity) hp
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  have he : |4*s*a| = 4*a := by rcases hs with rfl | rfl <;> simp [abs_of_pos ha',abs_mul]
  rw [he]
  nlinarith [sq_sqrt ha'.le, sqrt_nonneg a]

lemma comp_wave {s a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y => wave s (a*y)) (flux s (a*x) / x) x := by
  convert! (dwave s (mul_pos ha hx)).comp x ((hasDerivAt_id' x).const_mul a) using 1
  field_simp

lemma comp_flux {s a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y => flux s (a*y)) (4*s*a * wave s (a*x)) x := by
  convert! (dflux s (mul_pos ha hx)).comp x ((hasDerivAt_id' x).const_mul a) using 1
  ring

section

variable {a p : ℝ} (s : ℝ)

lemma component_first (ha : 0 < a) (hp : 0 < p) (i : Bool) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (component s a p i)
      (rateOf s a p i * mon i x * component s a p (!i) x / x) x := by
  cases i with
  | false =>
    convert! comp_wave (s := s) ha hx using 1
    simp [rateOf,mon,component]
    field_simp
  | true =>
    convert! (comp_flux (s := s) ha hx).div_const p using 1
    simp [rateOf,mon,component]
    field_simp

lemma component_second (ha : 0 < a) (hp : 0 < p) (i : Bool) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => rateOf s a p i * mon i y * component s a p (!i) y)
      (4*s*a * component s a p i x + shiftOf s a p i * component s a p false x) x := by
  cases i with
  | false =>
    convert! ((comp_flux (s := s) ha hx).div_const p).const_mul (p * 1) using 1
    simp [component,shiftOf]
    field_simp
  | true =>
    convert! ((hasDerivAt_id' x).const_mul (4*s*a/p)).mul
      (comp_wave (s := s) ha hx) using 1
    simp [component,shiftOf]
    field_simp
    ring

lemma setup_control {s : ℝ} (hs : SignOK s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a p : ℝ, 1 ≤ a → 4*√a ≤ p → ∀ i, Controlled (component s a p i) C := by
  obtain ⟨C,hC,H⟩ := estimates hs
  have hC' : 0 < C := one_pos.trans_le hC
  refine ⟨2*C,by positivity,fun a p ha hp i => ?_⟩
  have ha' : 0 < a := one_pos.trans_le ha
  have hr : 1 ≤ √a := by simpa using sqrt_le_sqrt ha
  have hp' : 0 < p := by linarith
  have hm : MapsTo (fun x => a*x) (Ioi 0) (Ioi 0) := fun _ hx => mul_pos ha' hx
  cases i with
  | false =>
    refine ⟨(wave_cont s).comp (by fun_prop) hm,fun x hx => ?_⟩
    have hw := (H 1 a x one_pos ha hx).1
    rw [show lg 1 = 1 by simp [lg], mul_one] at hw
    refine hw.trans ?_
    have hh : lg x ≤ 2 * size x ^ 2 := (lg_size hx).trans (by nlinarith [size_ge hx])
    linarith only [mul_le_mul_of_nonneg_left hh hC'.le]
  | true =>
    refine ⟨((flux_cont s).comp (by fun_prop) hm).div_const p, fun x hx => ?_⟩
    have hf := (H 1 a x one_pos ha hx).2
    rw [show lg 1 = 1 by simp [lg], mul_one, sqrt_mul ha'.le] at hf
    rw [component, abs_div, abs_of_pos hp', div_le_iff₀ hp']
    have hz := one_pos.trans_le (size_ge hx)
    have hm' : 1 + √a*√x ≤ p * (2*size x) := by
      have he := mul_le_mul_of_nonneg_left (sqrt_size hx) hp'.le
      nlinarith [mul_le_mul_of_nonneg_right (show √a ≤ p by linarith) (sqrt_nonneg x)]
    refine hf.trans ?_
    have ht := mul_le_mul (lg_size hx) hm' (by positivity) hz.le
    linarith only [mul_le_mul_of_nonneg_left ht hC'.le]

end

section

lemma oscillator {s : ℝ} (hs : SignOK s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a p : ℝ, 1 ≤ a → 4*√a ≤ p →
      ∃ A : Osc p C (4*s*a), A.val false = fun x => wave s (a*x) := by
  obtain ⟨C,hC,H⟩ := setup_control hs
  refine ⟨C,hC,fun a p ha hp => ?_⟩
  have ha' : 0 < a := one_pos.trans_le ha
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  exact ⟨{
    val := component s a p
    rate := rateOf s a p
    shift := shiftOf s a p
    controlled := H a p ha hp
    rate_le := by
      intro i
      cases i
      · simp [rateOf, abs_of_pos hp']
      · exact rate_bound hs ha hp
    shift_le := by
      intro i
      cases i
      · simpa [shiftOf] using hp'.le
      · exact rate_bound hs ha hp
    first := component_first s ha' hp'
    second := component_second s ha' hp'
  }, rfl⟩

variable {p C D l m : ℝ}
variable (A : Osc p C l) (B : Osc p D m)

def theta (i : Bool) (x : ℝ) := A.rate i * mon i x * A.val (!i) x

def bracket (i j : Bool) (x : ℝ) :=
  theta A i x * B.val j x - A.val i x * theta B j x

lemma bracket_deriv (i j : Bool) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (bracket A B i j)
      ((l-m) * A.val i x * B.val j x +
        A.shift i * A.val false x * B.val j x - B.shift j * A.val i x * B.val false x) x := by
  convert! ((A.second i x hx).mul (B.first j x hx)).sub
    ((A.first i x hx).mul (B.second j x hx)) using 1
  ring

end

/-! ## The Lagrange identity -/

section

def monMul (q : ℝ → ℝ) (i : Bool) := fun x => q x * mon i x

variable {p C D l m : ℝ} {q r : ℝ → ℝ}
variable (A : Osc p C l) (B : Osc p D m)

def bracketValue (q : ℝ → ℝ) (i j : Bool) :=
  A.rate i * pairing (monMul q i) (A.val (!i)) (B.val j) -
    B.rate j * pairing (monMul q j) (A.val i) (B.val (!j))

lemma bracket_data (hc : 0 < C) (hd : 0 < D) (hq : Laurent q) (i j : Bool) :
    IntegralData (fun x => smoothWeight x * q x * bracket A B i j x)
      (bracketValue A B q i j) := by
  have ha := (hq.mul (mon_laurent i)).data hc hd (A.controlled (!i)) (B.controlled j)
  have hb := (hq.mul (mon_laurent j)).data hc hd (A.controlled i) (B.controlled (!j))
  convert! (ha.scale (A.rate i)).sub (hb.scale (B.rate j)) using 1
  funext x
  unfold bracket theta density
  ring

def cross (q : ℝ → ℝ) (i j : Bool) (x : ℝ) :=
  (l-m)*density q (A.val i) (B.val j) x +
  A.shift i * density q (A.val false) (B.val j) x -
  B.shift j * density q (A.val i) (B.val false) x

lemma product_deriv (i j : Bool) {x : ℝ} (hx : 0 < x)
    (hw : HasDerivAt (fun z => smoothWeight z * q z) (smoothWeight x * r x) x) :
    HasDerivAt (fun z => smoothWeight z * q z * bracket A B i j z)
      (smoothWeight x * r x * bracket A B i j x + cross A B q i j x) x := by
  convert! hw.mul (bracket_deriv A B i j hx) using 1
  unfold cross density
  ring

lemma by_parts (hc : 0 < C) (hd : 0 < D) (hq : Laurent q) (hr : Laurent r)
    (hw : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun z => smoothWeight z * q z) (smoothWeight x * r x) x) (i j : Bool) :
    bracketValue A B r i j +
      ((l-m) * pairing q (A.val i) (B.val j) +
      A.shift i * pairing q (A.val false) (B.val j) -
      B.shift j * pairing q (A.val i) (B.val false)) = 0 := by
  have h (k u : Bool) := hq.data hc hd (A.controlled k) (B.controlled u)
  exact (bracket_data A B hc hd hq i j).ftc
    ((bracket_data A B hc hd hr i j).add
      ((((h i j).scale (l-m)).add ((h false j).scale (A.shift i))).sub
        ((h i false).scale (B.shift j))))
    (fun _ hx => product_deriv A B i j hx (hw _ hx))

end

/-! ## Induction on the order of decay -/

/-- One integration gains one power of separation. -/
lemma one_gain {s p t z e a b c d u v w y K A B C D : ℝ}
    (_hs : 0 ≤ s) (hp : 0 < p) (ht : 0 ≤ t) (hg : p*s ≤ |e|)
    (ha : |a| ≤ p) (hb : |b| ≤ p) (hc : |c| ≤ p) (hd : |d| ≤ p)
    (hz : t*|z| ≤ K) (hu : t*|u| ≤ A) (hv : t*|v| ≤ B)
    (hw : t*|w| ≤ C) (hy : t*|y| ≤ D)
    (he : a*u - b*v + (e*z + c*w - d*y) = 0) :
    t * (1+s) * |z| ≤ K + A + B + C + D := by
  have h : |e| * |z| ≤ p * (|u| + |v| + |w| + |y|) := by
    rw [← abs_mul, show e*z = b*v - a*u - c*w + d*y by linarith]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    apply (add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans
    simp only [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg u),
      mul_le_mul_of_nonneg_right hb (abs_nonneg v),
      mul_le_mul_of_nonneg_right hc (abs_nonneg w),
      mul_le_mul_of_nonneg_right hd (abs_nonneg y)]
  have h' := (mul_le_mul_of_nonneg_right hg (abs_nonneg z)).trans h
  rw [mul_assoc] at h'
  have h'' := le_of_mul_le_mul_left h' hp
  linarith only [mul_le_mul_of_nonneg_left h'' ht, hz, hu, hv, hw, hy]

lemma decay (N : ℕ) {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    {q : ℝ → ℝ} (hq : Laurent q) (i j : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ p l m s : ℝ, 0 < p → 0 ≤ s → p*s ≤ |l-m| →
      ∀ (A : Osc p C l) (B : Osc p D m),
      (1+s)^N * |pairing q (A.val i) (B.val j)| ≤ K := by
  induction N generalizing q i j with
  | zero =>
    obtain ⟨K,hK,H⟩ := hq.uniform hc hd
    refine ⟨K,hK,fun _ _ _ _ _ _ _ A B => ?_⟩
    simpa only [pow_zero, one_mul] using (H _ _ (A.controlled i) (B.controlled j)).2
  | succ n ih =>
    obtain ⟨r,hr,Hr⟩ := hq.byParts
    obtain ⟨K,hK,H⟩ := ih hq i j
    obtain ⟨K₁,h₁,H₁⟩ := ih (hr.mul (mon_laurent i)) (!i) j
    obtain ⟨K₂,h₂,H₂⟩ := ih (hr.mul (mon_laurent j)) i (!j)
    obtain ⟨K₃,h₃,H₃⟩ := ih hq false j
    obtain ⟨K₄,h₄,H₄⟩ := ih hq i false
    refine ⟨K + K₁ + K₂ + K₃ + K₄, by positivity, fun p l m s hp hs he A B => ?_⟩
    rw [pow_succ]
    exact one_gain hs hp (by positivity) he (A.rate_le i) (B.rate_le j)
      (A.shift_le i) (B.shift_le j) (H _ _ _ _ hp hs he A B) (H₁ _ _ _ _ hp hs he A B)
      (H₂ _ _ _ _ hp hs he A B) (H₃ _ _ _ _ hp hs he A B) (H₄ _ _ _ _ hp hs he A B)
      (by_parts A B hc hd hq hr Hr i j)

lemma separated {s t a b : ℝ} (hs : SignOK s) (ht : SignOK t)
    (ha : 0 < a) (hb : 0 < b) :
    4*(√a+√b) * |√a-√b| ≤ |4*s*a - 4*t*b| := by
  have he : 4*(√a+√b) * |√a-√b| = |4*a - 4*b| := by
    rw [show 4*a-4*b = 4*(√a+√b) * (√a-√b) by
      nlinarith [sq_sqrt ha.le, sq_sqrt hb.le], abs_mul,
      abs_of_pos (show 0 < 4*(√a+√b) by positivity)]
  rw [he]
  have h₁ : |4*s*a| = 4*a := by rcases hs with rfl | rfl <;> simp [abs_mul,abs_of_pos ha]
  have h₂ : |4*t*b| = 4*b := by rcases ht with rfl | rfl <;> simp [abs_mul,abs_of_pos hb]
  simpa only [h₁,h₂] using abs_abs_sub_abs_le_abs_sub (4*s*a) (4*t*b)

def mode (s a x : ℝ) := wave s (a*x)
def mixed (s t a b : ℝ) := pairing (fun _ => 1) (mode s a) (mode t b)

lemma mixed_bound {s t : ℝ} (hs : SignOK s) (ht : SignOK t) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      IntegralData (density (fun _ => 1) (mode s a) (mode t b)) (mixed s t a b) ∧
      (1+|√a-√b|)^N * |mixed s t a b| ≤ K := by
  obtain ⟨C,hc,Hc⟩ := oscillator hs
  obtain ⟨D,hd,Hd⟩ := oscillator ht
  obtain ⟨K,hk,Hk⟩ := decay N hc hd (.const 1) false false
  refine ⟨K,hk,fun a b ha hb => ?_⟩
  have ha' : 0 < a := one_pos.trans_le ha
  have hb' : 0 < b := one_pos.trans_le hb
  let p := 4*(√a+√b)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨A,hA⟩ := Hc a p ha (by unfold p; linarith [sqrt_nonneg b])
  obtain ⟨B,hB⟩ := Hd b p hb (by unfold p; linarith [sqrt_nonneg a])
  have hi := (Laurent.const 1).data hc hd (A.controlled false) (B.controlled false)
  have h := Hk _ _ _ _ hp (abs_nonneg _) (separated hs ht ha' hb') A B
  rw [hA,hB] at hi h
  exact ⟨hi,h⟩

lemma combine {a b : ℝ}
    (h₁ : IntegralData (density (fun _ => 1) (mode 1 a) (mode 1 b)) (mixed 1 1 a b))
    (h₂ : IntegralData (density (fun _ => 1) (mode 1 a) (mode (-1) b)) (mixed 1 (-1) a b))
    (h₃ : IntegralData (density (fun _ => 1) (mode (-1) a) (mode 1 b)) (mixed (-1) 1 a b))
    (h₄ : IntegralData (density (fun _ => 1) (mode (-1) a) (mode (-1) b)) (mixed (-1) (-1) a b)) :
    weightedKernel smoothWeight a b = (4/π)^2 *
      (mixed 1 1 a b + mixed 1 (-1) a b + mixed (-1) 1 a b + mixed (-1) (-1) a b) := by
  have h := (((h₁.add h₂).add h₃).add h₄).scale ((4/π)^2)
  rw [← h.value, weightedKernel]
  apply integral_congr_ae
  filter_upwards with x
  rw [input_eq,input_eq]
  unfold density mode
  ring

lemma rapid (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
    |weightedKernel smoothWeight a b| ≤ C / (1 + |√a - √b|)^N := by
  have hp : SignOK 1 := Or.inl rfl
  have hm : SignOK (-1) := Or.inr rfl
  obtain ⟨K₁,h₁,H₁⟩ := mixed_bound hp hp N
  obtain ⟨K₂,h₂,H₂⟩ := mixed_bound hp hm N
  obtain ⟨K₃,h₃,H₃⟩ := mixed_bound hm hp N
  obtain ⟨K₄,h₄,H₄⟩ := mixed_bound hm hm N
  refine ⟨(4/π)^2 * (K₁+K₂+K₃+K₄), by positivity, fun a b ha hb => ?_⟩
  obtain ⟨i₁,b₁⟩ := H₁ a b ha hb
  obtain ⟨i₂,b₂⟩ := H₂ a b ha hb
  obtain ⟨i₃,b₃⟩ := H₃ a b ha hb
  obtain ⟨i₄,b₄⟩ := H₄ a b ha hb
  rw [le_div_iff₀ (by positivity), combine i₁ i₂ i₃ i₄, abs_mul, abs_of_nonneg (sq_nonneg _),
    mul_assoc, mul_comm _ ((1 + |√a - √b|)^N)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have aux {x y u v A B : ℝ} (hu : 0 ≤ u) (hx : u*|x| ≤ A) (hy : u*|y| ≤ B)
      (h : v = x+y) : u*|v| ≤ A+B := by
    rw [h]
    exact (mul_le_mul_of_nonneg_left (abs_add_le x y) hu).trans
      (by rw [mul_add]; exact add_le_add hx hy)
  have hn : 0 ≤ (1 + |√a - √b|)^N := by positivity
  exact aux hn (aux hn (aux hn b₁ b₂ rfl) b₃ rfl) b₄ rfl

end

end OMA.S_mo_401871

open OMA.S_mo_401871

theorem OMA.solution : type_of% @OMA.S_mo_401871.main := by
  refine ⟨⟨weight_smooth, fun x _ => weight_pos x, weight_moment, rapid⟩, ?_⟩
  intro h hc hp hi
  obtain ⟨η,hη,H⟩ := hi
  have hh : Admissible h η := ⟨hc,hp,hη,H⟩
  exact ⟨fun _ _ ha hb => hh.product (test_input ha) (test_input hb),
    fun R M _ _ => hh.unbounded R M⟩
