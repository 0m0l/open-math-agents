import OMAStatements.S_arxiv_2209_10203
import Mathlib

-- Problem: Dyadic models for fluid equations: a survey
-- Credit: @ywb10150011

/-!
# Pathwise uniqueness for the inviscid stochastic dyadic system

Test the two solutions x and y together with z = x - y, up to shell L.
Take the sum of three logarithms of regularized quadratic energies and
truncate the sum at R. The weights are different in the three blocks.

* For each solution the logarithmic second-order term absorbs the
  nonlinear transport edge by edge. Up to n the weight is q^(-j).
  Beyond n it is q^(n-2j), so the flux is constant up to the last
  edge. We retain the negative drift at n.
* For z use (n-j)₊ q^(-j) / n and regularization ε. The drift error
  at n is of order q^n / (n ε) times the energy in shell n. Where
  the test can increase, both single-solution denominators are
  bounded by exp(R+1). We can thus absorb this error by choosing n
  large for fixed R and ε.
* Only then choose L. The remaining boundary error is bounded in
  expectation by a constant times q^n times the expected time-integrated
  energy of shell L+1, which tends to zero at fixed n.

The resulting expectation bound is independent of R and ε. For any
fixed positive gap in one coordinate we can make the test equal R
on that event for arbitrarily large R. Continuity gives the simultaneous
claim from a countable dense set of times.

The finite-dimensional estimate (System.test_bound) is derived from
the left sums in the question. It uses independence of the increments,
a scalar log inequality with a fourth-order remainder, and localization
on the sampled data. In particular the random coefficients need not
be functions of the projected state.
-/

namespace Cascade
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory OMA.S_arxiv_2209_10203
open scoped Topology ENNReal NNReal BigOperators

/-! ## Logarithmic tests and a single Gaussian update -/

section

/- The proof uses a logarithmic energy. This scalar bound retains a fixed part
of the negative second-order term, with only a fourth-order error in the step. -/
lemma log_step {u v r : ℝ} (hr : 0 ≤ r) (hp : 0 < 1 + (u + v) + r)
    (hs : (u + v)^2 ≤ 4*r) :
    Real.log (1 + (u + v) + r) ≤ u + v + r - v^2/16 + u^2/8 + r^2/4 := by
  let z := Real.sqrt (1 + (u + v) + r)
  have hz : 0 < z := Real.sqrt_pos.2 hp
  have he : z^2 = 1 + (u + v) + r := Real.sq_sqrt hp.le
  have hl : Real.log (1 + (u + v) + r) ≤ 2*(z - 1) := by
    rw [← he, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hz]
  have hm : (z-1)^2 ≤ r := by
    by_contra! h
    have hn : 2*z < 2+u+v := by linarith
    nlinarith [sq_lt_sq₀ (by positivity : 0 ≤ 2*z) (by linarith : 0 ≤ 2+u+v) |>.2 hn]
  have hr' : ((z-1)^2-r)^2 ≤ r^2 := by
    nlinarith [mul_nonneg (sq_nonneg (z-1)) (sub_nonneg.mpr hm)]
  have hq : (u+v)^2 ≤ 8*(z-1)^2 + 2*r^2 := by
    have ha : (z-1)^2-r = (u+v) - 2*(z-1) := by linarith
    rw [ha] at hr'
    nlinarith [sq_nonneg (u+v - 4*(z-1))]
  linarith [show v^2 ≤ 2*(u+v)^2 + 2*u^2 by nlinarith [sq_nonneg (2*u+v)]]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Weighted Euclidean product. -/
def dot (w x y : I → ℝ) : ℝ := ∑ i, w i * x i * y i

def sqn (w x : I → ℝ) : ℝ := ∑ i, w i * x i ^ 2

lemma sqn_nn {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (x : I → ℝ) :
    0 ≤ sqn w x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

lemma sqn_add (w x y : I → ℝ) :
    sqn w (x+y) = sqn w x + 2 * dot w x y + sqn w y := by
  unfold sqn dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

lemma dot_sq {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : I → ℝ) :
    dot w x y ^ 2 ≤ sqn w x * sqn w y := by
  have h (t : ℝ) : 0 ≤ sqn w x * t^2 - 2 * dot w x y * t + sqn w y := by
    unfold dot sqn
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    exact (show 0 ≤ w i * (t * x i - y i)^2 from
      mul_nonneg (hw i) (sq_nonneg _)).trans_eq (by ring)
  have ha := sqn_nn hw x
  rcases ha.eq_or_lt with ha|ha
  · have hd : dot w x y = 0 := by
      unfold sqn at ha
      have hx := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun i => w i * x i ^ 2)
        (fun i _ => mul_nonneg (hw i) (sq_nonneg _))).mp ha.symm
      exact Finset.sum_eq_zero fun i hi => by
        rcases mul_eq_zero.mp (hx i hi) with h|h
        · simp [h]
        · simp [sq_eq_zero_iff.mp h]
    simp [hd, ← ha]
  · have hh := h (dot w x y / sqn w x)
    field_simp at hh
    nlinarith

lemma sqn_bdd (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) {K : ℝ} (hk : ∀ i, |x i| ≤ K) :
    sqn w x ≤ (∑ i, w i) * K^2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_left₀ (abs_nonneg (x i)) (hk i) 2) (hw i)

end

section

variable {I J : Type} [Fintype I] [Fintype J]

structure Weight (I : Type) where
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  c : ℝ
  pos : 0 < c

namespace Weight

variable (a : Weight I)

/-- The offset is included inside the logarithm, to allow zero initial differences. -/
def den (x : I → ℝ) := a.c + sqn a.w x
def val (x : I → ℝ) := Real.log (a.den x / a.c)

lemma den_ge (x : I → ℝ) : a.c ≤ a.den x :=
  le_add_of_nonneg_right (sqn_nn a.nn x)

lemma den_pos (x : I → ℝ) : 0 < a.den x := a.pos.trans_le (a.den_ge x)

lemma val_nn (x : I → ℝ) : 0 ≤ a.val x :=
  Real.log_nonneg ((one_le_div a.pos).2 (a.den_ge x))

lemma val_cont : Continuous a.val := by
  have h : Continuous a.den := by unfold den sqn; fun_prop
  exact (h.div_const a.c).log fun x => (div_pos (a.den_pos x) a.pos).ne'

lemma dot_le (x y : I → ℝ) :
    (dot a.w x y)^2 ≤ a.den x * sqn a.w y :=
  (dot_sq a.nn x y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left a.pos.le) (sqn_nn a.nn y))

lemma val_step (x b z : I → ℝ) (h : ℝ) :
    let d := a.den x
    let e := h • b + z
    a.val (x+e) - a.val x ≤
      (2*h*dot a.w x b + 2*dot a.w x z + sqn a.w e) / d -
      (dot a.w x z)^2 / (4*d^2) +
      (h^2 * sqn a.w b / (2*a.c) + (sqn a.w e)^2 / (4*a.c^2)) := by
  intro d e
  have hd : 0 < d := a.den_pos x
  have hc := a.pos
  have hdc : a.c ≤ d := a.den_ge x
  have he : dot a.w x e = h * dot a.w x b + dot a.w x z := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let u := 2*h*dot a.w x b / d
  let v := 2*dot a.w x z / d
  let r := sqn a.w e / d
  have hr : 0 ≤ r := div_nonneg (sqn_nn a.nn e) hd.le
  have hp : a.den (x+e) / d = 1 + (u+v) + r := by
    rw [show a.den (x+e) = d + 2*dot a.w x e + sqn a.w e by
      simp only [d, den, sqn_add]; ring, he]
    unfold u v r
    field_simp
    <;> ring
  have hs : (u + v)^2 ≤ 4*r := by
    rw [show u+v = 2*dot a.w x e / d by unfold u v; rw [he]; ring]
    unfold r
    field_simp
    nlinarith [a.dot_le x e]
  have hb : u^2 / 8 ≤ h^2 * sqn a.w b / (2*a.c) := by
    have ht : a.c * (dot a.w x b)^2 ≤ d^2 * sqn a.w b :=
      calc
        _ ≤ d * (dot a.w x b)^2 := mul_le_mul_of_nonneg_right hdc (sq_nonneg _)
        _ ≤ d * (d * sqn a.w b) := mul_le_mul_of_nonneg_left (a.dot_le x b) hd.le
        _ = _ := by ring
    unfold u
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg h)]
  have hq : r^2 / 4 ≤ sqn a.w e ^ 2 / (4*a.c^2) := by
    unfold r
    rw [div_pow, ← div_mul_eq_div_div, mul_comm (d^2)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  have hl := log_step hr (hp ▸ div_pos (a.den_pos (x+e)) hd) hs
  rw [← hp] at hl
  unfold val
  rw [← Real.log_div (div_pos (a.den_pos (x+e)) hc).ne' (div_pos hd hc).ne',
    div_div_div_cancel_right₀ hc.ne']
  refine hl.trans ?_
  rw [show (2*h*dot a.w x b + 2*dot a.w x z + sqn a.w e) / d = u+v+r by
    unfold u v r; ring, show dot a.w x z ^ 2 / (4*d^2) = v^2 / 16 by unfold v; ring]
  linarith

end Weight

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {J : Type} [Fintype J] {h : ℝ} {z : Ω → J → ℝ}

/-- No numerical evaluation of the fourth moment is needed. -/
def fourth : ℝ := ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1

lemma fourth_nn : 0 ≤ fourth := integral_nonneg (fun _ => by positivity)

structure StepLaw (P : Measure Ω) (h : ℝ) (z : Ω → J → ℝ) : Prop where
  meas : Measurable z
  lp : ∀ j, MemLp (fun ω => z ω j) 4 P
  avg : ∀ j, (∫ ω, z ω j ∂P) = 0
  diag : ∀ j, (∫ ω, (z ω j)^2 ∂P) = h
  off : ∀ i j, i ≠ j → (∫ ω, z ω i * z ω j ∂P) = 0
  quart : ∀ j, (∫ ω, z ω j ^ 4 ∂P) = fourth * h ^ 2

lemma stepLaw_mk (hh : 0 ≤ h) (hz : Measurable z)
    (hlaw : ∀ j, P.map (fun ω => z ω j) = gaussianReal 0 h.toNNReal)
    (hi : ∀ i j, i ≠ j → IndepFun (fun ω => z ω i) (fun ω => z ω j) P) :
    StepLaw P h z := by
  have hm (j) : Measurable (fun ω => z ω j) := (measurable_pi_apply j).comp hz
  have ha (j) : (∫ ω, z ω j ∂P) = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := h.toNNReal), ← hlaw j,
      integral_map (hm j).aemeasurable (by fun_prop)]
  refine ⟨hz, ?_, ha, ?_, ?_, ?_⟩
  · intro j
    have hx : MemLp id 4 (P.map (fun ω => z ω j)) := by
      rw [hlaw]
      exact memLp_id_gaussianReal' _ (by norm_num)
    exact hx.comp_of_map (hm j).aemeasurable
  · intro j
    have he := variance_fun_id_gaussianReal (μ := 0) (v := h.toNNReal)
    rw [variance_eq_integral (by fun_prop)] at he
    simp only [integral_id_gaussianReal, sub_zero, Real.coe_toNNReal h hh] at he
    rw [← he, ← hlaw j, integral_map (hm j).aemeasurable (by fun_prop)]
  · intro i j hn
    have hei := (hi i j hn).integral_mul_eq_mul_integral
      (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable
    simpa only [Pi.mul_def, ha, zero_mul] using hei
  · intro j
    have he : (gaussianReal 0 1).map (fun x => Real.sqrt h * x) =
        gaussianReal 0 h.toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      exact (Real.sq_sqrt hh).trans (Real.coe_toNNReal h hh).symm
    calc
      _ = ∫ u : ℝ, u^4 ∂P.map (fun ω => z ω j) := by
        rw [integral_map (hm j).aemeasurable (by fun_prop)]
      _ = ∫ u : ℝ, u^4 * h^2 ∂gaussianReal 0 1 := by
        rw [hlaw, ← he, integral_map (by fun_prop) (by fun_prop)]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [mul_pow, show (Real.sqrt h)^4 = h^2 by rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt hh],
          mul_comm]
      _ = _ := integral_mul_const _ _

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {J : Type} [Fintype J] {h : ℝ} {z : Ω → J → ℝ}

def row (g z : J → ℝ) : ℝ := ∑ j, g j * z j
def rowVar (g : J → ℝ) : ℝ := ∑ j, (g j)^2

lemma int_four {x : Ω → ℝ} (hx : MemLp x 4 P) :
    Integrable (fun ω => (x ω)^4) P := by
  have ht : MemLp x (↑(4 : ℕ) : ℝ≥0∞) P := by simpa using hx
  simpa only [Real.norm_eq_abs, Even.pow_abs (by norm_num : Even 4)] using
    ht.integrable_norm_pow'

namespace StepLaw

variable (hz : StepLaw P h z)
include hz

lemma lpRow (g : J → ℝ) : MemLp (fun ω => row g (z ω)) 4 P :=
  memLp_finsetSum _ (f := fun j ω => g j * z ω j) fun j _ => (hz.lp j).const_mul _

lemma intRow (g : J → ℝ) : Integrable (fun ω => row g (z ω)) P :=
  (hz.lpRow g).integrable (by norm_num)

lemma meanRow (g : J → ℝ) : (∫ ω, row g (z ω) ∂P) = 0 := by
  unfold row
  erw [integral_finsetSum _ fun j _ => ((hz.lp j).integrable (by norm_num)).const_mul (g j)]
  simp only [integral_const_mul, hz.avg, mul_zero, Finset.sum_const_zero]

lemma sqRow (g : J → ℝ) :
    (∫ ω, row g (z ω)^2 ∂P) = h * rowVar g := by
  classical
  have hz2 (j) := (hz.lp j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hr2 := (hz.lpRow g).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hc (j : J) : (∫ ω, z ω j * row g (z ω) ∂P) = g j * h := by
    simp only [row, Finset.mul_sum, mul_left_comm (z _ j) (g _)]
    erw [integral_finsetSum _ fun k _ =>
      ((hz2 j).integrable_mul (hz2 k)).const_mul (g k)]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.mul_apply, integral_const_mul, ← sq, hz.diag]
    · intro k _ hne
      simp only [Pi.mul_apply, integral_const_mul, hz.off j k (Ne.symm hne), mul_zero]
    · simp
  have he (ω : Ω) : row g (z ω)^2 = ∑ j, g j * (z ω j * row g (z ω)) := by
    rw [sq]
    conv => lhs; lhs; unfold row
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  simp only [he]
  erw [integral_finsetSum _ fun j _ => ((hz2 j).integrable_mul hr2).const_mul (g j)]
  unfold rowVar
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.mul_apply, integral_const_mul, hc j]; ring

lemma shiftedSq (b : ℝ) (g : J → ℝ) :
    (∫ ω, (h*b + row g (z ω))^2 ∂P) = h^2 * b^2 + h * rowVar g := by
  have hs := ((hz.lpRow g).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  simp only [add_sq]
  erw [integral_add ((integrable_const _).add ((hz.intRow g).const_mul _)) hs,
    integral_add (integrable_const _) ((hz.intRow g).const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, hz.meanRow,
    hz.sqRow, mul_zero, add_zero, mul_pow]

end StepLaw

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {J : Type} [Fintype J] {h : ℝ} {z : Ω → J → ℝ}

lemma square_sum (x : J → ℝ) :
    (∑ j, x j)^2 ≤ (Fintype.card J : ℝ) * ∑ j, x j^2 := by
  simpa only [Finset.card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x))

lemma fourth_sum (x : J → ℝ) :
    (∑ j, x j)^4 ≤ (Fintype.card J : ℝ)^3 * ∑ j, x j^4 := by
  calc
    _ = ((∑ j, x j)^2)^2 := by ring
    _ ≤ ((Fintype.card J : ℝ) * ∑ j, x j^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (square_sum x) _
    _ ≤ _ := by
      rw [mul_pow, show (Fintype.card J : ℝ)^3 =
        (Fintype.card J : ℝ)^2 * Fintype.card J by ring, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (square_sum (fun j => x j ^ 2)).trans_eq
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)

def rowRem (b : ℝ) (g : J → ℝ) : ℝ :=
  8 * (b^4 + (Fintype.card J : ℝ)^3 * ∑ j, g j ^ 4 * fourth)

lemma sum_four (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h1 : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (x^2-y^2)]

namespace StepLaw
variable (hz : StepLaw P h z)
include hz

lemma shiftedLp (b : ℝ) (g : J → ℝ) : MemLp (fun ω => h*b + row g (z ω)) 4 P :=
  (memLp_const (h*b) : MemLp (fun _ : Ω => h*b) 4 P).add (hz.lpRow g)

lemma shifted4 (b : ℝ) (g : J → ℝ) (hh : h ∈ Icc (0:ℝ) 1) :
    (∫ ω, (h*b + row g (z ω))^4 ∂P) ≤ h^2 * rowRem b g := by
  let n := (Fintype.card J : ℝ)
  have hi (j : J) : Integrable (fun ω => g j ^ 4 * (z ω j)^4) P :=
    (int_four (hz.lp j)).const_mul _
  have hu (ω : Ω) : (h*b + row g (z ω))^4 ≤
      8*(h^2*b^4 + n^3 * ∑ j, g j ^ 4 * (z ω j)^4) := by
    apply (sum_four _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine add_le_add ?_ ?_
    · rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_of_le_one hh.1 hh.2 (by decide)
    · simpa only [n, row, mul_pow] using fourth_sum (fun j => g j * z ω j)
  apply (integral_mono (int_four (hz.shiftedLp b g))
    (((integrable_const _).add ((integrable_finsetSum _ fun j _ => hi j).const_mul
      (n^3))).const_mul 8) hu).trans_eq
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((integrable_finsetSum _ fun j _ => hi j).const_mul _), integral_const,
    integral_const_mul, integral_finsetSum _ fun j _ => hi j]
  simp only [probReal_univ, one_smul, integral_const_mul, hz.quart]
  rw [show (∑ j, g j ^ 4 * (fourth * h ^ 2)) = (∑ j, g j^4 * fourth) * h^2 by
    rw [Finset.sum_mul]; simp only [mul_assoc]]
  unfold rowRem n
  ring

end StepLaw

end

section

variable {I J : Type} [Fintype I] [Fintype J]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : ℝ} {z : Ω → J → ℝ}

def mult (g : I → J → ℝ) (v : J → ℝ) := fun i => row (g i) v
def trans (w x : I → ℝ) (g : I → J → ℝ) : J → ℝ :=
  fun j => ∑ i, w i * x i * g i j

lemma dot_mult (w x : I → ℝ) (g : I → J → ℝ) (v : J → ℝ) :
    dot w x (mult g v) = row (trans w x g) v := by
  simp only [dot, mult, trans, row, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

def energyRate (w : I → ℝ) (g : I → J → ℝ) := ∑ i, w i * rowVar (g i)

def sqRem (w b : I → ℝ) (g : I → J → ℝ) :=
  (Fintype.card I : ℝ) * ∑ i, w i ^ 2 * rowRem (b i) (g i)

namespace StepLaw

variable (hz : StepLaw P h z)
include hz

lemma intShift (w b : I → ℝ) (g : I → J → ℝ) :
    Integrable (fun ω => sqn w (h • b + mult g (z ω))) P := by
  unfold sqn
  exact integrable_finsetSum _ fun i _ =>
    (((hz.shiftedLp (b i) (g i)).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq).const_mul (w i)

lemma expShift (w b : I → ℝ) (g : I → J → ℝ) :
    (∫ ω, sqn w (h • b + mult g (z ω)) ∂P) =
      h^2 * sqn w b + h * energyRate w g := by
  simp only [sqn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mult]
  rw [integral_finsetSum _ fun i _ => (((hz.shiftedLp (b i) (g i)).mono_exponent
    (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq).const_mul (w i)]
  unfold energyRate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hz.shiftedSq]; ring

lemma boundShift (w b : I → ℝ) (g : I → J → ℝ) (hh : h ∈ Icc (0:ℝ) 1) :
    Integrable (fun ω => sqn w (h • b + mult g (z ω)) ^ 2) P ∧
      (∫ ω, sqn w (h • b + mult g (z ω)) ^ 2 ∂P) ≤ h^2 * sqRem w b g := by
  let U (i : I) (ω : Ω) := h*b i + row (g i) (z ω)
  let B := fun ω => (Fintype.card I : ℝ) * ∑ i, w i^2 * (U i ω)^4
  have hi (i : I) : Integrable (fun ω => w i^2 * (U i ω)^4) P :=
    (int_four (hz.shiftedLp (b i) (g i))).const_mul _
  have hB : Integrable B P := (integrable_finsetSum _ fun i _ => hi i).const_mul _
  have hb (ω : Ω) : sqn w (h • b + mult g (z ω))^2 ≤ B ω := by
    apply (square_sum (fun i => w i * (U i ω)^2)).trans_eq
    unfold B
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have ht : Integrable (fun ω => sqn w (h • b + mult g (z ω)) ^ 2) P :=
    hB.mono' ((hz.intShift w b g).aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb ω)
  refine ⟨ht, (integral_mono ht hB hb).trans ?_⟩
  unfold B sqRem
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i, mul_left_comm (h^2) _ _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul, mul_left_comm (h^2) (w i ^ 2)]
  exact mul_le_mul_of_nonneg_left (hz.shifted4 (b i) (g i) hh) (sq_nonneg _)

end StepLaw

end

section

variable {I J : Type} [Fintype I] [Fintype J]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : ℝ} {z : Ω → J → ℝ}

namespace Weight
variable (a : Weight I)

/-- An upper bound on the generator. Retaining one eighth of the Itô correction suffices. -/
def rate (x b : I → ℝ) (g : I → J → ℝ) :=
  (2 * dot a.w x b + energyRate a.w g) / a.den x -
  rowVar (trans a.w x g) / (4 * a.den x ^ 2)

def rem (b : I → ℝ) (g : I → J → ℝ) :=
  sqn a.w b / a.c + sqn a.w b / (2*a.c) + sqRem a.w b g / (4*a.c^2)

def major (x b : I → ℝ) (g : I → J → ℝ) (h : ℝ) (v : J → ℝ) :=
  (2*h*dot a.w x b + 2*row (trans a.w x g) v + sqn a.w (h • b + mult g v)) / a.den x -
    (row (trans a.w x g) v)^2 / (4*a.den x^2) +
    (h^2 * sqn a.w b / (2*a.c) + (sqn a.w (h • b + mult g v))^2 / (4*a.c^2))

lemma major_step (x b : I → ℝ) (g : I → J → ℝ) (h : ℝ) (v : J → ℝ) :
    a.val (x + (h • b + mult g v)) - a.val x ≤ a.major x b g h v := by
  simpa only [major, dot_mult] using a.val_step x b (mult g v) h

lemma int_major (x b : I → ℝ) (g : I → J → ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (hz : StepLaw P h z) :
    Integrable (fun ω => a.major x b g h (z ω)) P ∧
    (∫ ω, a.major x b g h (z ω) ∂P) ≤ h * a.rate x b g + h^2 * a.rem b g := by
  let l := trans a.w x g
  have hr := (hz.intRow l).const_mul 2
  have hr2 := ((hz.lpRow l).mono_exponent
    (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have he := hz.intShift a.w b g
  obtain ⟨he2, hb⟩ := hz.boundShift a.w b g hh
  have hi := (((integrable_const (2*h*dot a.w x b)).add hr).add he).div_const (a.den x)
  have hj := hr2.div_const (4*a.den x^2)
  have hk := (integrable_const (h^2*sqn a.w b / (2*a.c))).add (he2.div_const (4*a.c^2))
  refine ⟨(hi.sub hj).add hk, ?_⟩
  unfold major
  erw [integral_add (hi.sub hj) hk, integral_sub hi hj,
    integral_div, integral_add ((integrable_const _).add hr) he,
    integral_add (integrable_const _) hr, integral_const_mul 2,
    hz.meanRow, hz.expShift, integral_div, hz.sqRow,
    integral_add (integrable_const _) (he2.div_const _), integral_div (4*a.c^2)]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  have hd := a.den_pos x
  have hc := a.pos
  have hu := div_le_div_of_nonneg_left (sqn_nn a.nn b) hc (a.den_ge x)
  unfold l at *
  unfold rate rem
  linear_combination (h^2) * hu + (1 / (4*a.c^2)) * hb

end Weight

end

section

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : ℝ} {z : Ω → J → ℝ}

/-- A finite family of logarithmic test functions with a common upper truncation. -/
structure Test (I D : Type) where
  a : D → Weight I
  R : ℝ
  pos : 0 < R

namespace Test
variable (p : Test I D)

def total (x : I → ℝ) := ∑ d, (p.a d).val x
def value (x : I → ℝ) := min p.R (p.total x)
def cost (x b : I → ℝ) (g : I → J → ℝ) :=
  min 1 (max 0 (p.R + 1 - p.total x)) * max 0 (∑ d, (p.a d).rate x b g)
def error (b : I → ℝ) (g : I → J → ℝ) :=
  max 0 (∑ d, (p.a d).rem b g)

lemma total_cont : Continuous p.total :=
  continuous_finsetSum _ fun d _ => (p.a d).val_cont

lemma value_cont : Continuous p.value :=
  continuous_const.min p.total_cont

lemma value_nn (x : I → ℝ) : 0 ≤ p.value x :=
  le_min p.pos.le (Finset.sum_nonneg fun d _ => (p.a d).val_nn _)

lemma value_le (x : I → ℝ) : p.value x ≤ p.R := min_le_left _ _

lemma cost_nn (x b : I → ℝ) (g : I → J → ℝ) : 0 ≤ p.cost x b g :=
  mul_nonneg (le_min zero_le_one (le_max_left ..)) (le_max_left ..)

lemma cost_zero (x : I → ℝ) : p.cost x 0 (0 : I → J → ℝ) = 0 := by
  simp [cost, Weight.rate, dot, energyRate, rowVar, trans]

lemma cost_le (x b : I → ℝ) (g : I → J → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hb : p.total x < p.R + 1 → (∑ d, (p.a d).rate x b g) ≤ K) :
    p.cost x b g ≤ K := by
  unfold cost
  by_cases hx : p.total x < p.R + 1
  · exact (mul_le_of_le_one_left (le_max_left _ _) (min_le_left _ _)).trans (max_le hk (hb hx))
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hx)), min_eq_right zero_le_one, zero_mul]
    exact hk

lemma int_value (X : Ω → I → ℝ) (hx : Measurable X) : Integrable (fun ω => p.value (X ω)) P :=
  Integrable.of_bound (p.value_cont.measurable.comp hx).aestronglyMeasurable p.R
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (p.value_nn _)]
      exact p.value_le _)

lemma step (x b : I → ℝ) (g : I → J → ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (hz : StepLaw P h z) :
    (∫ ω, p.value (x + (h • b + mult g (z ω))) ∂P) - p.value x ≤
      h * p.cost x b g + h^2 * p.error b g := by
  let y (ω : Ω) := x + (h • b + mult g (z ω))
  have my : Measurable y := by
    have hm : Measurable z := hz.meas
    unfold y mult row
    fun_prop
  have hi : Integrable (fun ω => p.value (y ω)) P := p.int_value y my
  suffices (∫ ω, p.value (y ω) - p.value x ∂P) ≤ h * p.cost x b g + h^2 * p.error b g by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at this
    exact this
  by_cases hx : p.total x ≤ p.R
  · have hm (d : D) := (p.a d).int_major x b g hh hz
    have hI (d : D) := (hm d).1
    have hstep (ω : Ω) : p.value (y ω) - p.value x ≤
        ∑ d, (p.a d).major x b g h (z ω) := by
      rw [show p.value x = p.total x from min_eq_right hx]
      refine (sub_le_sub (min_le_right p.R (p.total (y ω))) (le_refl _)).trans ?_
      unfold total
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun d _ => (p.a d).major_step x b g h (z ω)
    refine (integral_mono (hi.sub (integrable_const _))
      (integrable_finsetSum _ fun d _ => hI d) hstep).trans ?_
    rw [integral_finsetSum _ fun d _ => hI d]
    refine (Finset.sum_le_sum (s := Finset.univ) fun d _ => (hm d).2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold cost error
    rw [min_eq_left (le_max_of_le_right (by linarith : 1 ≤ p.R+1-p.total x)), one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hh.1)
      (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _))
  · refine (integral_nonpos fun ω => sub_nonpos.mpr ?_).trans
      (add_nonneg (mul_nonneg hh.1 (p.cost_nn x b g))
        (mul_nonneg (sq_nonneg _) (le_max_left ..)))
    rw [show p.value x = p.R from min_eq_left (le_of_not_ge hx)]
    exact p.value_le _

end Test

end

section

abbrev Coeff (I J : Type) := (I → ℝ) × (I → J → ℝ)
abbrev Data (I J : Type) := (I → ℝ) × Coeff I J

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]

namespace Weight
variable (a : Weight I)

def coarse (b : I → ℝ) (g : I → J → ℝ) :=
  1 + (sqn a.w b + energyRate a.w g) / a.c

lemma rate_le (x b : I → ℝ) (g : I → J → ℝ) :
    a.rate x b g ≤ a.coarse b g := by
  have he : 0 ≤ energyRate a.w g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (a.nn i)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb : 2 * dot a.w x b ≤ a.den x + sqn a.w b := by
    nlinarith [a.dot_le x b, a.den_pos x, sqn_nn a.nn b,
      sq_nonneg (a.den x - sqn a.w b)]
  unfold rate coarse
  refine (sub_le_self _ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by norm_num) (sq_nonneg _)))).trans ?_
  calc
    _ ≤ (a.den x + (sqn a.w b + energyRate a.w g)) / a.den x :=
      div_le_div_of_nonneg_right (by linarith) (a.den_pos x).le
    _ ≤ _ := by
      rw [add_div, div_self (a.den_pos x).ne']
      exact add_le_add le_rfl (div_le_div_of_nonneg_left
        (add_nonneg (sqn_nn a.nn b) he) a.pos (a.den_ge x))

lemma rate_cont : Continuous (fun y : Data I J => a.rate y.1 y.2.1 y.2.2) := by
  have h (x : I → ℝ) := (a.den_pos x).ne'
  have h' (x : I → ℝ) : 4 * a.den x ^ 2 ≠ 0 := by have := a.den_pos x; positivity
  have hc : Continuous a.den := by unfold den sqn; fun_prop
  unfold rate dot energyRate rowVar trans
  fun_prop (disch := intro; first | apply h | apply h')

lemma rem_cont : Continuous (fun y : Coeff I J => a.rem y.1 y.2) := by
  unfold rem sqRem sqn rowRem
  fun_prop

lemma coarse_cont : Continuous (fun y : Coeff I J => a.coarse y.1 y.2) := by
  unfold coarse sqn energyRate rowVar
  fun_prop

end Weight

namespace Test
variable (p : Test I D)

lemma cost_cont : Continuous (fun y : Data I J => p.cost y.1 y.2.1 y.2.2) := by
  have ht : Continuous (fun y : Data I J => p.total y.1) := p.total_cont.comp continuous_fst
  have hs : Continuous (fun y : Data I J => ∑ d, (p.a d).rate y.1 y.2.1 y.2.2) :=
    continuous_finsetSum _ fun d _ => (p.a d).rate_cont
  unfold cost
  fun_prop

lemma cost_bound (J : Type) [Fintype J] (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Coeff I J, ‖y‖ ≤ K →
      p.error y.1 y.2 ≤ C ∧ ∀ x, p.cost x y.1 y.2 ≤ C := by
  let B (y : Coeff I J) :=
    max (p.error y.1 y.2) (∑ d, (p.a d).coarse y.1 y.2)
  have hc : Continuous B :=
    (continuous_const.max (continuous_finsetSum _ fun d _ => (p.a d).rem_cont)).max
      (continuous_finsetSum _ fun d _ => (p.a d).coarse_cont)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Coeff I J) K).bddAbove_image hc.continuousOn
  refine ⟨max 0 C, le_max_left .., fun y hy => ?_⟩
  have hu : B y ≤ max 0 C := (hC (mem_image_of_mem B
    (show y ∈ Metric.closedBall (0 : Coeff I J) K by simpa using hy))).trans (le_max_right ..)
  refine ⟨(le_max_left _ _).trans hu, fun x => p.cost_le _ _ _ (le_max_left ..) fun _ => ?_⟩
  exact (Finset.sum_le_sum fun d _ => (p.a d).rate_le x y.1 y.2).trans
    ((le_max_right ..).trans hu)

end Test

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrate a bounded test of the old data and a fresh increment in two stages. -/
lemma independent_int {E B : Type*} [MeasurableSpace E] [MeasurableSpace B]
    {x : Ω → E} {v : Ω → B} (mx : Measurable x) (mv : Measurable v)
    (hi : IndepFun x v P) (f : E × B → ℝ) (mf : Measurable f)
    (hf : Integrable (fun z : Ω × Ω => f (x z.1, v z.2)) (P.prod P)) :
    (∫ ω, f (x ω, v ω) ∂P) = ∫ ω, ∫ β, f (x ω, v β) ∂P ∂P := by
  calc
    _ = ∫ z, f z ∂P.map (fun ω => (x ω,v ω)) := by
      rw [integral_map (mx.prodMk mv).aemeasurable mf.aestronglyMeasurable]
    _ = ∫ z : Ω × Ω, f (x z.1,v z.2) ∂P.prod P := by
      rw [hi.map_prod_eq_prod_map_map mx.aemeasurable mv.aemeasurable,
        Measure.map_prod_map _ _ mx mv, integral_map (mx.prodMap mv).aemeasurable
          mf.aestronglyMeasurable]
      rfl
    _ = _ := integral_prod _ hf

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]

def update (h : ℝ) (x : I → ℝ) (c : Coeff I J) (z : J → ℝ) : I → ℝ :=
  x + (h • c.1 + mult c.2 z)

lemma update_meas (h : ℝ) :
    Measurable (fun p : Data I J × (J → ℝ) => update h p.1.1 p.1.2 p.2) := by
  unfold update mult row
  fun_prop

namespace Test
variable (p : Test I D)

def stage (h : ℝ) (y : Data I J × (J → ℝ)) := p.value (update h y.1.1 y.1.2 y.2)

lemma stage_meas (h : ℝ) :
    Measurable (p.stage (I := I) (J := J) h) :=
  p.value_cont.measurable.comp (update_meas h)

lemma int_cost {X : Ω → I → ℝ} {b : Ω → Coeff I J}
    (mx : Measurable X) (mb : Measurable b) {K : ℝ} (hb : ∀ ω, ‖b ω‖ ≤ K) :
    Integrable (fun ω => p.cost (X ω) (b ω).1 (b ω).2) P := by
  obtain ⟨C,_,hc⟩ := p.cost_bound J K
  exact Integrable.of_bound (p.cost_cont.measurable.comp
    (mx.prodMk mb)).aestronglyMeasurable C (Eventually.of_forall fun ω => by
      dsimp
      rw [abs_of_nonneg (p.cost_nn ..)]
      exact (hc _ (hb ω)).2 _)

lemma step_int {X : Ω → I → ℝ} {b : Ω → Coeff I J} {z : Ω → J → ℝ}
    {h K C : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (mx : Measurable X) (mb : Measurable b) (hb : ∀ ω, ‖b ω‖ ≤ K)
    (he : ∀ y : Coeff I J, ‖y‖ ≤ K → p.error y.1 y.2 ≤ C)
    (hz : StepLaw P h z) (hi : IndepFun (fun ω => (X ω, b ω)) z P) :
    (∫ ω, p.value (update h (X ω) (b ω) (z ω)) ∂P) - (∫ ω, p.value (X ω) ∂P) ≤
      h * (∫ ω, p.cost (X ω) (b ω).1 (b ω).2 ∂P) + h^2 * C := by
  let f (w : Ω × Ω) := p.value (update h (X w.1) (b w.1) (z w.2))
  have hf : Integrable f (P.prod P) :=
    p.int_value (fun w : Ω × Ω => update h (X w.1) (b w.1) (z w.2))
      ((update_meas h).comp ((mx.prodMk mb).prodMap hz.meas))
  have ht : (∫ ω, p.value (update h (X ω) (b ω) (z ω)) ∂P) =
      ∫ ω, ∫ β, f (ω,β) ∂P ∂P :=
    independent_int (mx.prodMk mb) hz.meas hi (p.stage h) (p.stage_meas h) hf
  rw [ht, ← integral_sub hf.integral_prod_left (p.int_value X mx)]
  have hc := p.int_cost (P := P) mx mb hb
  calc
    _ ≤ ∫ ω, h*p.cost (X ω) (b ω).1 (b ω).2 + h^2*C ∂P := by
      refine integral_mono (hf.integral_prod_left.sub (p.int_value X mx))
        ((hc.const_mul _).add (integrable_const _)) fun ω => ?_
      exact (p.step (X ω) (b ω).1 (b ω).2 hh hz).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (he _ (hb ω)) (sq_nonneg _)))
    _ = _ := by
      rw [integral_add (hc.const_mul _) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]

end Test

end

/-! ## Passing from uniform left sums to the test inequality -/

section

/- The next lemmas pass from the uniform left sums in the question to
a finite-dimensional test inequality. No Itô formula or stochastic integral
is being taken as a hypothesis. -/

def dt (t : ℝ) (m : ℕ) := t / (m:ℝ)
def node (t : ℝ) (m i : ℕ) := (i:ℝ) * dt t m

lemma node_zero (t : ℝ) (m : ℕ) : node t m 0 = 0 := by simp [node]

lemma node_end (t : ℝ) {m : ℕ} (hm : 0 < m) : node t m m = t := by
  have : (m:ℝ) ≠ 0 := by positivity
  unfold node dt
  field_simp

lemma node_succ (t : ℝ) (m i : ℕ) : node t m (i+1) = node t m i + dt t m := by
  simp [node, add_mul]

lemma node_mono {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : Monotone (node t m) :=
  fun _ _ hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg ht (by positivity))

lemma node_mem {t : ℝ} (ht : 0 ≤ t) {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    node t m i ∈ Icc 0 t := by
  simpa only [node_zero, node_end t hm] using
    (show node t m i ∈ Icc (node t m 0) (node t m m) from
      ⟨node_mono ht m (Nat.zero_le _), node_mono ht m hi⟩)

lemma dt_tendsto (t : ℝ) : Tendsto (dt t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

def riemann (t : ℝ) (m : ℕ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range m, dt t m * f (node t m i)

lemma riemann_limit {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun m => riemann t m f) atTop (𝓝 (∫ s in 0..t, f s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/(t+1)
  have he : 0 < e := div_pos hε (by linarith)
  obtain ⟨δ,hδ,hf'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) e he
  filter_upwards [(dt_tendsto t).eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with m hd hm
  have hg (i : ℕ) (hi : i ≤ m) := node_mem ht hm hi
  have hfI : IntervalIntegrable f volume 0 t :=
    (show ContinuousOn f (uIcc 0 t) by rwa [uIcc_of_le ht]).intervalIntegrable
  have hi (i : ℕ) (hi : i < m) :
      IntervalIntegrable f volume (node t m i) (node t m (i+1)) := by
    apply hfI.mono_set
    rw [uIcc_of_le ht, uIcc_of_le (node_mono ht m (Nat.le_succ i))]
    exact Icc_subset_Icc (hg i hi.le).1 (hg _ hi).2
  have hh := intervalIntegral.sum_integral_adjacent_intervals (a := node t m) (n := m) hi
  rw [node_zero, node_end t hm] at hh
  rw [Real.dist_eq, ← hh, riemann, ← Finset.sum_sub_distrib]
  have hdt : 0 ≤ dt t m := div_nonneg ht (by positivity)
  have hu (i : ℕ) (hi' : i ∈ Finset.range m) :
      |dt t m * f (node t m i) - ∫ s in node t m i..node t m (i+1), f s| ≤ e * dt t m := by
    have hlt := Finset.mem_range.mp hi'
    have hle := node_mono ht m (Nat.le_succ i)
    have heq : dt t m * f (node t m i) =
        ∫ _s in node t m i..node t m (i+1), f (node t m i) := by
      rw [intervalIntegral.integral_const, node_succ, add_sub_cancel_left, smul_eq_mul]
    rw [heq, ← intervalIntegral.integral_sub intervalIntegrable_const (hi i hlt), ← Real.norm_eq_abs]
    have ha : ∀ x ∈ uIoc (node t m i) (node t m (i+1)), ‖f (node t m i) - f x‖ ≤ e := by
      rw [uIoc_of_le hle]
      intro x hx
      rw [← dist_eq_norm]
      refine (hf' (node t m i) (hg i hlt.le) x
        ⟨(hg i hlt.le).1.trans hx.1.le, hx.2.trans (hg (i+1) hlt).2⟩ ?_).le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
      rw [node_succ] at hx
      linarith [hx.2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ha).trans ?_
    rw [node_succ, add_sub_cancel_left, abs_of_nonneg hdt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hu).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, ← node, node_end t hm]
  unfold e
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < t+1)]
  linarith

end

section

/-- Bounded distance. We only need a uniform bound for the expectations
at individual nodes, never convergence of a pathwise maximum. -/
def bd {E : Type*} [PseudoMetricSpace E] (x y : E) := min 1 (dist x y)

lemma bd0 {E : Type*} [PseudoMetricSpace E] (x : E) : bd x x = 0 := by simp [bd]

lemma bd_nn {E : Type*} [PseudoMetricSpace E] (x y : E) : 0 ≤ bd x y :=
  le_min zero_le_one dist_nonneg

lemma bd_triangle {E : Type*} [PseudoMetricSpace E] (x y z : E) :
    bd x z ≤ bd x y + bd y z := by
  unfold bd
  have ht := dist_triangle x y z
  have h1 := dist_nonneg (x := x) (y := y)
  have h2 := dist_nonneg (x := y) (y := z)
  grind

lemma bd_add (x y a b : ℝ) : bd (x+a) (y+b) ≤ bd x y + bd a b := by
  simpa only [bd, dist_add_left, dist_add_right] using bd_triangle (x+a) (y+a) (y+b)

lemma bd_sub (x y a b : ℝ) : bd (x-a) (y-b) ≤ bd x y + bd a b := by
  simpa only [bd, sub_eq_add_neg, dist_neg_neg] using bd_add x y (-a) (-b)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

lemma int_bd {x y : Ω → E} (hx : Measurable x) (hy : Measurable y) :
    Integrable (fun ω => bd (x ω) (y ω)) P := by
  refine Integrable.of_bound (measurable_const.min (hx.dist hy)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bd_nn _ _)]
  exact min_le_left _ _

lemma bd_limit {x y : ℕ → Ω → E} {w : Ω → E}
    (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => x n ω) atTop (𝓝 (w ω)))
    (hb : ∀ᵐ ω ∂P, Tendsto (fun n => y n ω) atTop (𝓝 (w ω))) :
    Tendsto (fun n => ∫ ω, bd (x n ω) (y n ω) ∂P) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (int_bd (P := P) (hx n) (hy n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (bd_nn _ _)]
    exact min_le_left _ _
  · filter_upwards [ha,hb] with ω hu hv
    simpa only [bd, dist_self, min_eq_right zero_le_one] using
      (tendsto_const_nhds (x := (1:ℝ))).min (hu.dist hv)

lemma inMeasure_bd {x : ℕ → Ω → E} {w : Ω → E} (hx : ∀ n, Measurable (x n))
    (hw : Measurable w) (ht : TendstoInMeasure P x atTop w) :
    Tendsto (fun n => ∫ ω, bd (x n ω) (w ω) ∂P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨v,_,hv⟩ := (ht.comp hu).exists_seq_tendsto_ae
  exact ⟨v, bd_limit (x := fun n => x (u (v n))) (y := fun _ => w)
    (fun _ => hx _) (fun _ => hw) hv (Eventually.of_forall fun _ => tendsto_const_nhds)⟩

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} {F : Filtration ℝ mΩ} {T : ℝ}

/-- Finite coordinates only. The diffusion coefficients may depend on
coordinates outside the chosen list. -/
structure System (P : Measure Ω) (F : Filtration ℝ mΩ) (T : ℝ) (I J : Type)
    [Fintype I] [Fintype J] where
  X : ℝ → Ω → I → ℝ
  B : ℝ → Ω → Coeff I J
  W : ℝ → Ω → J → ℝ
  mx : ∀ t ∈ Icc 0 T, Measurable[F t] (X t)
  mb : ∀ t ∈ Icc 0 T, Measurable[F t] (B t)
  mw : ∀ t ∈ Icc 0 T, Measurable[F t] (W t)
  law : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t →
    StepLaw P (t-s) (fun ω => W t ω - W s ω)
  fresh : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t →
    Indep (F s) (MeasurableSpace.comap (fun ω => W t ω - W s ω)
      (inferInstance : MeasurableSpace (J → ℝ))) P
  paths : ∀ᵐ ω ∂P,
    ContinuousOn (fun t => X t ω) (Icc 0 T) ∧ ContinuousOn (fun t => B t ω) (Icc 0 T)
  sums : ∀ t ∈ Ioc 0 T, ∀ i : I,
    Tendsto (fun m : ℕ => ∫ ω, bd
      (X 0 ω i + ∑ j ∈ Finset.range m,
        (dt t m * (B (node t m j) ω).1 i +
          row ((B (node t m j) ω).2 i) (W (node t m (j+1)) ω - W (node t m j) ω)))
      (X t ω i) ∂P) atTop (𝓝 0)

namespace System
variable (s : System P F T I J)

lemma X_meas {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (s.X t) :=
  (s.mx _ ht).mono (F.le t) le_rfl

lemma B_meas {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (s.B t) :=
  (s.mb _ ht).mono (F.le t) le_rfl

lemma Xcoord (i : I) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (fun ω => s.X t ω i) := (measurable_pi_apply i).comp (s.X_meas ht)

lemma paths_on {t : ℝ} (ht : t ≤ T) : ∀ᵐ ω ∂P,
    ContinuousOn (fun r => s.X r ω) (Icc 0 t) ∧ ContinuousOn (fun r => s.B r ω) (Icc 0 t) := by
  filter_upwards [s.paths] with ω h
  exact ⟨h.1.mono (Icc_subset_Icc le_rfl ht), h.2.mono (Icc_subset_Icc le_rfl ht)⟩

def data (t : ℝ) (ω : Ω) : Data I J := (s.X t ω, s.B t ω)

lemma data_meas {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable[F t] (s.data t) :=
  (s.mx _ ht).prodMk (s.mb _ ht)

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J) (t : ℝ) (m : ℕ) (K : ℝ)

/-- All sampled data, including the current left endpoint, are bounded. -/
def active (i : ℕ) : Set Ω :=
  {ω | ∀ j ≤ i, ‖s.data (node t m j) ω‖ ≤ K}

def cut (i : ℕ) : Ω → Coeff I J :=
  (s.active t m K i).indicator (s.B (node t m i))

def dw (i : ℕ) (ω : Ω) := s.W (node t m (i+1)) ω - s.W (node t m i) ω

def part (i : ℕ) (ω : Ω) : I → ℝ :=
  dt t m • (s.cut t m K i ω).1 + mult (s.cut t m K i ω).2 (s.dw t m i ω)

def app (i : ℕ) (ω : Ω) : I → ℝ :=
  s.X 0 ω + ∑ j ∈ Finset.range i, s.part t m K j ω

lemma app0 (ω : Ω) : s.app t m K 0 ω = s.X 0 ω := by simp [app]
lemma app_succ (i : ℕ) (ω : Ω) : s.app t m K (i+1) ω =
    update (dt t m) (s.app t m K i ω) (s.cut t m K i ω) (s.dw t m i ω) := by
  rw [app, Finset.sum_range_succ, ← add_assoc]
  rfl

variable {t m K}

lemma active_antitone {i j : ℕ} (h : i ≤ j) : s.active t m K j ⊆ s.active t m K i :=
  fun _ hx n hn => hx n (hn.trans h)

lemma cut_bound (hK : 0 ≤ K) (i : ℕ) (ω : Ω) : ‖s.cut t m K i ω‖ ≤ K := by
  unfold cut
  by_cases h : ω ∈ s.active t m K i
  · rw [Set.indicator_of_mem h]
    exact (norm_snd_le (s.data (node t m i) ω)).trans (h i le_rfl)
  · rw [Set.indicator_of_notMem h, norm_zero]; exact hK

lemma nod {t T : ℝ} {m i : ℕ} (ht : t ∈ Ioc 0 T) (hm : 0 < m) (hi : i ≤ m) :
    node t m i ∈ Icc 0 T :=
  Icc_subset_Icc le_rfl ht.2 (node_mem ht.1.le hm hi)

lemma active_meas (K : ℝ) (ht : t ∈ Ioc 0 T) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    MeasurableSet[F (node t m i)] (s.active t m K i) := by
  change MeasurableSet[F (node t m i)] {ω | ∀ j ≤ i, ‖s.data (node t m j) ω‖ ≤ K}
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
  have aux {m : MeasurableSpace Ω} (f : Ω → Data I J) (hf : Measurable[m] f) :
      MeasurableSet[m] {ω | ‖f ω‖ ≤ K} := measurableSet_le hf.norm measurable_const
  exact aux _ ((s.data_meas (nod ht hm (hj.trans hi))).mono
    (F.mono (node_mono ht.1.le m hj)) le_rfl)

lemma cut_meas (K : ℝ) (ht : t ∈ Ioc 0 T) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    Measurable[F (node t m i)] (s.cut t m K i) :=
  (s.mb _ (nod ht hm hi)).indicator (s.active_meas K ht hm hi)

lemma dw_meas (ht : t ∈ Ioc 0 T) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    Measurable[F (node t m (i+1))] (s.dw t m i) :=
  (s.mw _ (nod ht hm hi)).sub ((s.mw _ (nod ht hm hi.le)).mono
    (F.mono (node_mono ht.1.le m (Nat.le_succ i))) le_rfl)

lemma dw_law (ht : t ∈ Ioc 0 T) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    StepLaw P (dt t m) (s.dw t m i) := by
  have hd : 0 < dt t m := div_pos ht.1 (by positivity)
  have h := s.law _ (nod ht hm hi.le) _ (nod ht hm hi)
    (by rw [node_succ]; exact lt_add_of_pos_right _ hd)
  rw [show node t m (i+1) - node t m i = dt t m by rw [node_succ, add_sub_cancel_left]] at h
  exact h

lemma dw_indep {E : Type*} [MeasurableSpace E] (ht : t ∈ Ioc 0 T) (hm : 0 < m)
    {i : ℕ} (hi : i < m) {Y : Ω → E} (hy : Measurable[F (node t m i)] Y) :
    IndepFun Y (s.dw t m i) P := by
  have hd : 0 < dt t m := div_pos ht.1 (by positivity)
  exact indep_of_indep_of_le_left (s.fresh _ (nod ht hm hi.le) _ (nod ht hm hi)
    (by rw [node_succ]; exact lt_add_of_pos_right _ hd)) hy.comap_le

lemma app_meas (K : ℝ) (ht : t ∈ Ioc 0 T) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    Measurable[F (node t m i)] (s.app t m K i) := by
  induction i with
  | zero =>
    rw [node_zero, show s.app t m K 0 = s.X 0 from funext (s.app0 t m K)]
    exact
      (s.mx 0 ⟨le_rfl,ht.1.le.trans ht.2⟩)
  | succ i ih =>
    have hm' := ((ih (Nat.le_of_succ_le hi)).prodMk
      (s.cut_meas K ht hm (Nat.le_of_succ_le hi))).mono
      (F.mono (node_mono ht.1.le m (Nat.le_succ i))) le_rfl
    rw [show s.app t m K (i+1) = fun ω => update (dt t m) (s.app t m K i ω)
      (s.cut t m K i ω) (s.dw t m i ω) from funext (s.app_succ t m K i)]
    exact (update_meas _).comp (hm'.prodMk (s.dw_meas ht hm hi))

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {J : Type} [Fintype J]
variable {g z : Ω → J → ℝ} {h K : ℝ}

def msBound (J : Type) [Fintype J] (K : ℝ) : ℝ := (Fintype.card J : ℝ)^2 * K^2

lemma rowSq (hz : StepLaw P h z) (mg : Measurable g)
    (hg : ∀ ω j, |g ω j| ≤ K) :
    MemLp (fun ω => row (g ω) (z ω)) 2 P ∧
    (∫ ω, row (g ω) (z ω)^2 ∂P) ≤ h * msBound J K := by
  have hi (j : J) : MemLp (fun ω => g ω j * z ω j) 2 P := by
    have h1 : MemLp (fun ω => g ω j) ⊤ P :=
      MemLp.of_bound ((measurable_pi_apply _).comp mg).aestronglyMeasurable K
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hg ω j)
    exact ((hz.lp j).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).mul' h1
  have hr : MemLp (fun ω => row (g ω) (z ω)) 2 P :=
    memLp_finsetSum _ (f := fun j ω => g ω j * z ω j) fun j _ => hi j
  have hu (ω : Ω) : row (g ω) (z ω)^2 ≤
      (Fintype.card J : ℝ) * ∑ j, K^2 * z ω j ^ 2 := by
    refine (square_sum (fun j => g ω j * z ω j)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hg ω j) 2) (sq_nonneg _)
  have hh (j : J) := ((hz.lp j).mono_exponent
    (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_sq.const_mul (K^2)
  refine ⟨hr,(integral_mono hr.integrable_sq
    ((integrable_finsetSum _ fun j _ => hh j).const_mul _) hu).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hh j]
  simp only [integral_const_mul, hz.diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, msBound]
  ring

lemma mart_sq {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hz : StepLaw P h z) (mg : Measurable g) (hg : ∀ ω j, |g ω j| ≤ K)
    (hi : ∀ j, IndepFun (fun ω => Y ω * g ω j) (fun ω => z ω j) P) :
    MemLp (fun ω => Y ω + row (g ω) (z ω)) 2 P ∧
    (∫ ω, (Y ω + row (g ω) (z ω))^2 ∂P) ≤ (∫ ω, Y ω ^ 2 ∂P) + h * msBound J K := by
  obtain ⟨hr,he⟩ := rowSq hz mg hg
  have hy (j : J) : MemLp (fun ω => Y ω * g ω j) 2 P := by
    have hv : MemLp (fun ω => g ω j) ⊤ P :=
      MemLp.of_bound ((measurable_pi_apply _).comp mg).aestronglyMeasurable K
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hg ω j)
    exact hv.mul' hY
  have hu (j : J) := (hy j).integrable_mul
    ((hz.lp j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hd : (∫ ω, Y ω * row (g ω) (z ω) ∂P) = 0 := by
    simp only [row, Finset.mul_sum, ← mul_assoc]
    erw [integral_finsetSum _ fun j _ => hu j]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact ((hi j).integral_mul_eq_mul_integral (hy j).aestronglyMeasurable
      (hz.lp j).aestronglyMeasurable).trans (by rw [hz.avg j, mul_zero])
  refine ⟨hY.add hr, ?_⟩
  have hx := (hY.integrable_mul hr).const_mul 2
  simp only [add_sq, mul_assoc]
  erw [integral_add (hY.integrable_sq.add hx) hr.integrable_sq,
    integral_add hY.integrable_sq hx, integral_const_mul, hd, mul_zero, add_zero]
  exact add_le_add le_rfl he

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)

def kick (t : ℝ) (m : ℕ) (K : ℝ) (i : I) (j : ℕ) (ω : Ω) : ℝ :=
  row ((s.cut t m K j ω).2 i) (s.dw t m j ω)

def mart (t : ℝ) (m : ℕ) (K : ℝ) (i : I) (l r : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Ico l r, s.kick t m K i j ω

variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma mart_succ (t : ℝ) (m : ℕ) (K : ℝ) (i : I) {l r : ℕ} (hl : l ≤ r) (ω : Ω) :
    s.mart t m K i l (r+1) ω = s.mart t m K i l r ω + s.kick t m K i r ω :=
  Finset.sum_Ico_succ_top hl _

lemma mart_meas (ht : t ∈ Ioc 0 T) (hm : 0 < m) (K : ℝ) (i : I)
    (l : ℕ) {r : ℕ} (hr : r ≤ m) :
    Measurable[F (node t m r)] (s.mart t m K i l r) := by
  apply Finset.measurable_fun_sum
  intro j hj
  have h := (Finset.mem_Ico.mp hj).2
  have hc := (s.cut_meas K ht hm (h.le.trans hr)).mono
    (F.mono (node_mono ht.1.le m h.le)) le_rfl
  have hd := (s.dw_meas ht hm (h.trans_le hr)).mono
    (F.mono (node_mono ht.1.le m (show j+1 ≤ r from h))) le_rfl
  unfold kick row
  fun_prop

lemma mart_bound (ht : t ∈ Ioc 0 T) (hm : 0 < m) (hK : 0 ≤ K)
    (i : I) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ m) :
    MemLp (s.mart t m K i l r) 2 P ∧
    (∫ ω, (s.mart t m K i l r ω)^2 ∂P) ≤
      (node t m r - node t m l) * msBound J K := by
  induction r, hl using Nat.le_induction with
  | base =>
    have hz : s.mart t m K i l l = (fun _ => 0) := by funext; simp [mart]
    rw [hz]
    exact ⟨memLp_const _, by simp⟩
  | succ r hl ih =>
    obtain ⟨hmr,her⟩ := ih (Nat.le_of_succ_le hr)
    have hy := s.mart_meas ht hm K i l (Nat.le_of_succ_le hr)
    let g := fun ω => (s.cut t m K r ω).2 i
    have hg : Measurable[F (node t m r)] g :=
      (measurable_pi_apply i).comp (s.cut_meas K ht hm (Nat.le_of_succ_le hr)).snd
    have hb (ω) (j : J) : |g ω j| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (g ω) j).trans ((norm_le_pi_norm (s.cut t m K r ω).2 i).trans
        ((norm_snd_le (s.cut t m K r ω)).trans (s.cut_bound hK _ _)))
    have hi (j : J) : IndepFun (fun ω => s.mart t m K i l r ω * g ω j)
        (fun ω => s.dw t m r ω j) P := by
      have hv := s.dw_indep ht hm hr (hy.mul ((measurable_pi_apply j).comp hg))
      exact hv.comp measurable_id (measurable_pi_apply j)
    obtain ⟨h1,h2⟩ := mart_sq hmr (s.dw_law ht hm hr)
      (hg.mono (F.le _) le_rfl) hb hi
    rw [show s.mart t m K i l (r+1) = fun ω =>
      s.mart t m K i l r ω + row (g ω) (s.dw t m r ω) from funext (s.mart_succ t m K i hl)]
    refine ⟨h1, h2.trans ((add_le_add her le_rfl).trans_eq ?_)⟩
    rw [node_succ]
    ring

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma app_coord (ht : t ∈ Ioc 0 T) (hm : 0 < m) (K : ℝ) (i : I)
    {j : ℕ} (hj : j ≤ m) :
    Measurable (fun ω => s.app t m K j ω i) :=
  (measurable_pi_apply _).comp ((s.app_meas K ht hm hj).mono (F.le _) le_rfl)

lemma app_dist (ht : t ∈ Ioc 0 T) (hm : 0 < m) (hK : 0 ≤ K)
    (i : I) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ m) (ω : Ω) :
    dist (s.app t m K r ω i) (s.app t m K l ω i) ≤
      (node t m r - node t m l)*K + |s.mart t m K i l r ω| := by
  have he : s.app t m K r ω i - s.app t m K l ω i =
      (∑ j ∈ Finset.Ico l r, dt t m * (s.cut t m K j ω).1 i) +
        s.mart t m K i l r ω := by
    simp only [app, Pi.add_apply, add_sub_add_left_eq_sub,
      Finset.sum_apply, ← Finset.sum_Ico_eq_sub _ hl]
    simp only [part, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      mart, kick, mult]
  rw [Real.dist_eq,he]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (j : ℕ) (_ : j ∈ Finset.Ico l r) :
      |dt t m * (s.cut t m K j ω).1 i| ≤ dt t m * K := by
    have hd : 0 ≤ dt t m := div_nonneg ht.1.le (by positivity)
    rw [abs_mul, abs_of_nonneg hd, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (s.cut_bound hK _ _))) hd
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hl]
  unfold node
  ring

lemma app_modulus (ht : t ∈ Ioc 0 T) (hm : 0 < m) (hK : 0 ≤ K)
    (i : I) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ m) {e : ℝ} (he : 0 < e) :
    (∫ ω, bd (s.app t m K r ω i) (s.app t m K l ω i) ∂P) ≤
      e + (node t m r - node t m l) * (K + msBound J K / e) := by
  obtain ⟨hs,hu⟩ := s.mart_bound ht hm hK i hl hr
  have h1 := int_bd (P := P) (s.app_coord ht hm K i hr) (s.app_coord ht hm K i (hl.trans hr))
  let c := (node t m r - node t m l)*K + e
  have hp (ω : Ω) : bd (s.app t m K r ω i) (s.app t m K l ω i) ≤
      c + (s.mart t m K i l r ω)^2 / e := by
    refine (min_le_right _ _).trans ((s.app_dist ht hm hK i hl hr ω).trans ?_)
    have hy (u : ℝ) : |u| ≤ e + u^2 / e := by
      field_simp
      nlinarith [sq_nonneg (|u|-e), sq_abs u]
    unfold c
    rw [add_assoc]
    exact add_le_add le_rfl (hy _)
  refine (integral_mono h1 ((integrable_const c).add (hs.integrable_sq.div_const _)) hp).trans ?_
  erw [integral_add (integrable_const _) (hs.integrable_sq.div_const _),
    integral_const, probReal_univ, one_smul, integral_div]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right hu he.le)).trans_eq ?_
  unfold c
  ring

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma X_modulus (ht : t ∈ Ioc 0 T) (i : I) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc 0 t, ∀ v ∈ Icc 0 t, dist u v < δ →
      (∫ ω, bd (s.X u ω i) (s.X v ω i) ∂P) ≤ e := by
  by_contra! hn
  choose u hu v hv hd hh using fun n : ℕ => hn _ (show 0 < 1/((n:ℝ)+1) by positivity)
  obtain ⟨x,hx,k,hk,hkx⟩ := isCompact_Icc.tendsto_subseq hu
  have hvx : Tendsto (v ∘ k) atTop (𝓝 x) := by
    apply hkx.congr_dist
    exact (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hk.tendsto_atTop
  have hm {r} (hr : r ∈ Icc 0 t) := s.Xcoord i (Icc_subset_Icc le_rfl ht.2 hr)
  have ha (w : ℕ → ℝ) (hw : ∀ n, w n ∈ Icc 0 t) (h : Tendsto (w ∘ k) atTop (𝓝 x)) :
      ∀ᵐ ω ∂P, Tendsto (fun n => s.X (w (k n)) ω i) atTop (𝓝 (s.X x ω i)) := by
    filter_upwards [s.paths_on ht.2] with ω hs
    exact ((continuous_apply i).tendsto _).comp
      ((hs.1 x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun _ => hw _⟩))
  have hl := bd_limit (x := fun n ω => s.X (u (k n)) ω i)
    (y := fun n ω => s.X (v (k n)) ω i) (fun _ => hm (hu _)) (fun _ => hm (hv _))
    (ha u hu hkx) (ha v hv hvx)
  exact he.not_ge (ge_of_tendsto hl (Eventually.of_forall fun _ => (hh _).le))

lemma active_full (K : ℝ) (ht : t ∈ Ioc 0 T) (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    MeasurableSet (s.active t m K j) :=
  F.le _ _ (s.active_meas K ht hm hj)

def gap (t : ℝ) (m : ℕ) (K : ℝ) (i : I) (j : ℕ) :=
  (s.active t m K j).indicator fun ω => bd (s.app t m K j ω i) (s.X (node t m j) ω i)

lemma gap_int (K : ℝ) (ht : t ∈ Ioc 0 T) (hm : 0 < m) (i : I) {j : ℕ} (hj : j ≤ m) :
    Integrable (s.gap t m K i j) P :=
  (int_bd (s.app_coord ht hm K i hj) (s.Xcoord i (nod ht hm hj))).indicator
    (s.active_full K ht hm hj)

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

def raw (t : ℝ) (m : ℕ) (i : I) (ω : Ω) :=
  s.X 0 ω i + ∑ j ∈ Finset.range m, (dt t m * (s.B (node t m j) ω).1 i +
    row ((s.B (node t m j) ω).2 i) (s.dw t m j ω))

lemma raw_meas (i : I) (ht : t ∈ Ioc 0 T) (hm : 0 < m) : Measurable (s.raw t m i) := by
  refine (s.Xcoord i ⟨le_rfl,ht.1.le.trans ht.2⟩).add (Finset.measurable_fun_sum _ fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have hb := s.B_meas (nod ht hm hj'.le)
  have hw := (s.dw_meas ht hm hj').mono (F.le _) le_rfl
  unfold row
  fun_prop

lemma app_raw {j : ℕ} (hj : 0 < j) {ω : Ω} (ha : ω ∈ s.active t m K j) (i : I) :
    s.app t m K j ω i = s.raw (node t m j) j i ω := by
  have hdt : dt (node t m j) j = dt t m := by
    rw [dt, node, mul_div_cancel_left₀ _ (by positivity)]
  have hn (k : ℕ) : node (node t m j) j k = node t m k := by
    unfold node at *
    rw [hdt]
  simp only [app, Pi.add_apply, Finset.sum_apply, raw, hdt, dw, hn]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := s.active_antitone (Finset.mem_range.mp hk).le ha
  simp only [part, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mult, cut, Set.indicator_of_mem h, dw]

lemma gap_end (K : ℝ) (i : I) (ht : t ∈ Ioc 0 T) (hm : 0 < m)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ m) :
    (∫ ω, s.gap t m K i j ω ∂P) ≤
      ∫ ω, bd (s.raw (node t m j) j i ω) (s.X (node t m j) ω i) ∂P := by
  have h : node t m j ∈ Ioc 0 T :=
    ⟨mul_pos (by positivity) (div_pos ht.1 (by positivity)), (nod ht hm hj').2⟩
  refine integral_mono (s.gap_int K ht hm i hj')
    (int_bd (s.raw_meas i h hj) (s.Xcoord i (nod ht hm hj'))) fun ω => ?_
  unfold gap
  by_cases ha : ω ∈ s.active t m K j
  · rw [Set.indicator_of_mem ha, s.app_raw hj ha]
  · rw [Set.indicator_of_notMem ha]; exact bd_nn _ _

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma coarse_node {L n : ℕ} (t : ℝ) (hn : 0 < n) (k : ℕ) :
    node t (L*n) (k*n) = node t L k := by
  simp only [node, dt, Nat.cast_mul, div_mul_eq_div_div]
  field_simp

lemma gap_coarse (ht : t ∈ Ioc 0 T) (K : ℝ) (i : I) {e : ℝ} (he : 0 < e)
    {L : ℕ} (hL : 0 < L) :
    ∀ᶠ n in atTop, ∀ k ≤ L, (∫ ω, s.gap t (L*n) K i (k*n) ω ∂P) ≤ e := by
  change ∀ᶠ n in atTop, ∀ k ∈ Set.Iic L, (∫ ω, s.gap t (L*n) K i (k*n) ω ∂P) ≤ e
  rw [eventually_all_finite (finite_Iic L)]
  intro k hk
  change k ≤ L at hk
  by_cases hk' : k = 0
  · subst k
    exact Eventually.of_forall fun _ => by
      simp [gap, app0, node_zero, bd0, he.le]
  have hp := Nat.pos_of_ne_zero hk'
  have htk : node t L k ∈ Ioc 0 T :=
    ⟨mul_pos (by positivity) (div_pos ht.1 (by positivity)), (nod ht hL hk).2⟩
  have hu : Tendsto (fun n => k*n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hp) tendsto_id
  have hl : Tendsto (fun n => ∫ ω, bd (s.raw (node t L k) (k*n) i ω)
      (s.X (node t L k) ω i) ∂P) atTop (𝓝 0) := (s.sums _ htk i).comp hu
  filter_upwards [hl.eventually (gt_mem_nhds he), eventually_gt_atTop 0] with n hh hn
  refine (s.gap_end K i ht (Nat.mul_pos hL hn) (Nat.mul_pos hp hn)
    (Nat.mul_le_mul_right n hk)).trans ?_
  rw [coarse_node (L := L) t hn k] <;> exact hh.le

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma gap_spread (ht : t ∈ Ioc 0 T) (hm : 0 < m) (hK : 0 ≤ K)
    (i : I) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ m) {e : ℝ} (he : 0 < e) :
    (∫ ω, s.gap t m K i r ω ∂P) ≤
      (e + (node t m r - node t m l) * (K + msBound J K / e)) +
      ((∫ ω, s.gap t m K i l ω ∂P) +
      ∫ ω, bd (s.X (node t m l) ω i) (s.X (node t m r) ω i) ∂P) := by
  have h1 := int_bd (P := P) (s.app_coord ht hm K i hr) (s.app_coord ht hm K i (hl.trans hr))
  have h2 := s.gap_int K ht hm i (hl.trans hr)
  have h3 := int_bd (P := P) (s.Xcoord i (nod ht hm (hl.trans hr))) (s.Xcoord i (nod ht hm hr))
  refine le_trans ?_ (add_le_add (s.app_modulus ht hm hK i hl hr he) le_rfl)
  erw [← integral_add h2 h3, ← integral_add h1 (h2.add h3)]
  refine integral_mono (s.gap_int K ht hm i hr) (h1.add (h2.add h3)) fun ω => ?_
  simp only [Pi.add_apply, gap]
  by_cases ha : ω ∈ s.active t m K r
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (s.active_antitone hl ha)]
    exact (bd_triangle _ _ _).trans (add_le_add le_rfl (bd_triangle _ _ _))
  · rw [Set.indicator_of_notMem ha]
    exact add_nonneg (bd_nn ..) (add_nonneg
      (Set.indicator_nonneg (fun _ _ => bd_nn ..) _) (bd_nn ..))

lemma mesh_fine {L n r : ℕ} (ht : 0 ≤ t) (hn : 0 < n) :
    node t (L*n) r - node t (L*n) (r/n*n) ≤ dt t L := by
  have hu : r ≤ (r/n+1)*n :=
    ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)).le
  have hx := node_mono ht (L*n) hu
  rw [coarse_node t hn, node_succ] at hx
  rw [coarse_node t hn]
  linarith

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma fact_large : Tendsto Nat.factorial atTop atTop :=
  tendsto_atTop_mono Nat.self_le_factorial tendsto_id

lemma on_multiples {q : ℕ → Prop} {L : ℕ} (hL : 0 < L)
    (h : ∀ᶠ n in atTop, q (L*n)) : ∀ᶠ n : ℕ in atTop, q n.factorial := by
  have hdiv : Tendsto (fun n : ℕ => n.factorial / L) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [fact_large.eventually (eventually_ge_atTop (a*L))] with n hn
    exact (Nat.le_div_iff_mul_le hL).mpr hn
  filter_upwards [hdiv.eventually h, eventually_ge_atTop L] with n hn hnl
  rwa [Nat.mul_div_cancel' (Nat.dvd_factorial hL hnl)] at hn

lemma gap_small (ht : t ∈ Ioc 0 T) (hK : 0 ≤ K) (i : I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ n.factorial, (∫ ω, s.gap t n.factorial K i r ω ∂P) ≤ ε := by
  let e := ε/4
  have he : 0 < e := by unfold e; positivity
  let A := max 0 (K + msBound J K / e)
  obtain ⟨δ,hδ,hu⟩ := s.X_modulus ht i he
  have hdt : Tendsto (fun n => dt t n * A) atTop (𝓝 0) := by
    simpa only [zero_mul] using (dt_tendsto t).mul_const A
  obtain ⟨L,hL,h1,h2⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((dt_tendsto t).eventually (gt_mem_nhds hδ)).and (hdt.eventually (gt_mem_nhds he)))).exists
  refine on_multiples (q := fun m => ∀ r ≤ m, (∫ ω, s.gap t m K i r ω ∂P) ≤ ε) hL ?_
  filter_upwards [s.gap_coarse ht K i he hL, eventually_gt_atTop 0] with n hc hn r hr
  have hm := Nat.mul_pos hL hn
  have hl := Nat.div_mul_le_self r n
  have hd := mesh_fine (L := L) (r := r) ht.1.le hn
  have hle := node_mono ht.1.le (L*n) hl
  have hb := hu _ (node_mem ht.1.le hm (hl.trans hr)) _ (node_mem ht.1.le hm hr)
    (by rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]; exact hd.trans_lt h1)
  have hx := hc (r/n) (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hr))
  have hy := (mul_le_mul_of_nonneg_left (show K + msBound J K / e ≤ A from le_max_right ..)
    (sub_nonneg.mpr hle)).trans
      ((mul_le_mul_of_nonneg_right hd (le_max_left 0 _)).trans h2.le)
  refine (s.gap_spread ht hm hK i hl hr he).trans ?_
  change _ ≤ e at hx
  unfold e at *
  linarith

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma uniform_test {f : Data I J → ℝ} (hf : Continuous f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, f x ∈ Icc 0 C) (K : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x y : I → ℝ) (b : Coeff I J), ‖(x,b)‖ ≤ K →
      |f (x,b) - f (y,b)| ≤ e + A * ∑ i, bd (y i) (x i) := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Data I J) (K+1)).uniformContinuousOn_of_continuous
      hf.continuousOn) e he
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  refine ⟨C/d, div_nonneg hc hd.le, fun x y b hk => ?_⟩
  by_cases hi : ∀ i, dist (x i) (y i) < d
  · have hu : dist (x,b) (y,b) < d := by
      rw [Prod.dist_eq]
      exact max_lt ((dist_pi_lt_iff hd).mpr hi) (by simpa using hd)
    have hx : dist (x,b) 0 ≤ K := by simpa using hk
    have hy : dist (y,b) 0 ≤ K+1 := by
      have hh := dist_triangle (y,b) (x,b) 0
      rw [dist_comm (y,b) (x,b)] at hh
      linarith [hu.trans_le (min_le_right δ 1)]
    have hm := h (x,b) (Metric.mem_closedBall.mpr (by linarith)) (y,b)
      (Metric.mem_closedBall.mpr hy) (hu.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hm
    exact hm.le.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hc hd.le)
      (Finset.sum_nonneg fun _ _ => bd_nn ..)))
  · push Not at hi
    obtain ⟨i,hi⟩ := hi
    have hs : d ≤ ∑ j, bd (y j) (x j) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => bd (y j) (x j))
        (fun _ _ => bd_nn ..) (Finset.mem_univ i))
      exact le_min (min_le_right ..) (by rwa [dist_comm])
    have hm := mul_le_mul_of_nonneg_left hs (div_nonneg hc hd.le)
    rw [div_mul_cancel₀ _ hd.ne'] at hm
    exact abs_le.mpr (by constructor <;> linarith [(hb (x,b)).1,(hb (x,b)).2,
      (hb (y,b)).1,(hb (y,b)).2])

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma compare (ht : t ∈ Ioc 0 T) (hK : 0 ≤ K) {f : Data I J → ℝ} (hf : Continuous f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, f x ∈ Icc 0 C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ n.factorial, ∀ a b : Ω → ℝ, Integrable a P → Integrable b P →
      (∀ ω ∈ s.active t n.factorial K r, a ω - b ω ≤
        |f (s.data (node t n.factorial r) ω) -
          f (s.app t n.factorial K r ω, s.B (node t n.factorial r) ω)|) →
      (∀ ω ∉ s.active t n.factorial K r, a ω ≤ b ω) →
      (∫ ω, a ω ∂P) ≤ (∫ ω, b ω ∂P) + ε := by
  let e := ε/2
  have he : 0 < e := half_pos hε
  obtain ⟨A,hA,h⟩ := uniform_test hf hc hb K he
  let D := A * (Fintype.card I : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  let δ := e/(D+1)
  have hp : 0 < δ := div_pos he (by positivity)
  have hd : D*δ ≤ e := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < D+1)]
    nlinarith
  filter_upwards [eventually_all.mpr fun i => s.gap_small ht hK i hp] with n hn r hr a b ha hb' hu hv
  have hgi (i : I) := s.gap_int K ht (Nat.factorial_pos n) i hr
  have hgs := integrable_finsetSum Finset.univ fun i _ => hgi i
  rw [← sub_le_iff_le_add', ← integral_sub ha hb']
  refine le_trans (integral_mono (ha.sub hb') ((integrable_const e).add (hgs.const_mul A)) ?_) ?_
  · intro ω
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hw : ω ∈ s.active t n.factorial K r
    · refine (hu ω hw).trans ?_
      simp only [gap, Set.indicator_of_mem hw]
      exact h _ _ _ (hw r le_rfl)
    · simp only [gap, Set.indicator_of_notMem hw, Finset.sum_const_zero, mul_zero, add_zero]
      exact (sub_nonpos.mpr (hv ω hw)).trans he.le
  · erw [integral_add (integrable_const e) (hgs.const_mul A), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_finsetSum _ fun i _ => hgi i]
    have hu' := Finset.sum_le_card_nsmul Finset.univ
      (fun i => ∫ ω, s.gap t n.factorial K i r ω ∂P) δ (fun i _ => hn i r hr)
    rw [Finset.card_univ, nsmul_eq_mul] at hu'
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu' hA)).trans ?_
    rw [← mul_assoc]
    change e + D*δ ≤ ε
    linarith [show e = ε/2 from rfl]

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

lemma bounded_int {f : Data I J → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, f x ∈ Icc 0 C) {u : ℝ} (hu : u ∈ Icc 0 T) :
    Integrable (fun ω => f (s.data u ω)) P :=
  Integrable.of_bound (hf.measurable.comp ((s.data_meas hu).mono
    (F.le _) le_rfl)).aestronglyMeasurable C (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
      exact (hb _).2)

def acc (t : ℝ) (f : Data I J → ℝ) (ω : Ω) := ∫ u in 0..t, f (s.data u ω)
def accM (t : ℝ) (f : Data I J → ℝ) (m : ℕ) (ω : Ω) :=
  riemann t m (fun u => f (s.data u ω))

lemma sum_acc (ht : t ∈ Ioc 0 T) {f : Data I J → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, f x ∈ Icc 0 C) (hm : 0 < m) :
    (∫ ω, s.accM t f m ω ∂P) =
      ∑ j ∈ Finset.range m, dt t m * (∫ ω, f (s.data (node t m j) ω) ∂P) := by
  unfold accM riemann
  rw [integral_finsetSum _ fun j hj =>
    (s.bounded_int hf hb (nod ht hm (Finset.mem_range.mp hj).le)).const_mul (dt t m)]
  simp_rw [integral_const_mul]

lemma acc_limit (ht : t ∈ Ioc 0 T) {f : Data I J → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, f x ∈ Icc 0 C) :
    Integrable (s.acc t f) P ∧ Tendsto (fun n : ℕ => ∫ ω, s.accM t f n.factorial ω ∂P)
      atTop (𝓝 (∫ ω, s.acc t f ω ∂P)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (s.accM t f n.factorial) P :=
    (integrable_finsetSum (Finset.range n.factorial) fun j hj =>
      (s.bounded_int hf hb (nod ht (Nat.factorial_pos n)
        (Finset.mem_range.mp hj).le)).const_mul (dt t n.factorial)).aestronglyMeasurable
  have hu (n : ℕ) : ∀ᵐ ω ∂P, ‖s.accM t f n.factorial ω‖ ≤ t*C := by
    refine Eventually.of_forall fun ω => ?_
    have hd : 0 ≤ dt t n.factorial := div_nonneg ht.1.le (by positivity)
    unfold accM riemann
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (dt t n.factorial * C) ?_).trans_eq ?_
    · intro i _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd (hb _).1)]
      exact mul_le_mul_of_nonneg_left (hb _).2 hd
    · rw [Finset.card_range,nsmul_eq_mul,← mul_assoc,← node,node_end t (Nat.factorial_pos _)]
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => s.accM t f n.factorial ω)
      atTop (𝓝 (s.acc t f ω)) := by
    filter_upwards [s.paths_on ht.2] with ω hw
    exact (riemann_limit ht.1.le (hf.comp_continuousOn (hw.1.prodMk hw.2))).comp fact_large
  have hb' : Integrable (fun _ : Ω => t*C) P := integrable_const _
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm hl,
    hasFiniteIntegral_of_dominated_convergence hb'.2 hu hl⟩,
    tendsto_integral_of_dominated_convergence _ hm hb' hu hl⟩

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

def good (t K : ℝ) : Set Ω :=
  ⋂ n : ℕ, s.active t n.factorial K n.factorial

lemma good_meas (ht : t ∈ Ioc 0 T) (K : ℝ) : MeasurableSet (s.good t K) :=
  MeasurableSet.iInter fun n => s.active_full K ht (Nat.factorial_pos n) le_rfl

lemma good_limit (ht : t ∈ Ioc 0 T) {u : Ω → ℝ} (hu : Integrable u P) :
    Tendsto (fun k : ℕ => ∫ ω, (s.good t k).indicator u ω ∂P) atTop (𝓝 (∫ ω, u ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => ‖u ω‖)
    (fun k => (hu.indicator (s.good_meas ht k)).aestronglyMeasurable) hu.norm
    (fun k => Eventually.of_forall fun _ => norm_indicator_le_norm_self ..) ?_
  filter_upwards [s.paths_on ht.2] with ω hw
  obtain ⟨C,hc⟩ := isCompact_Icc.bddAbove_image (hw.1.prodMk hw.2).norm
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with k hk
  symm
  apply Set.indicator_of_mem
  refine mem_iInter.mpr fun n j hj => ?_
  exact (hc (mem_image_of_mem _ (node_mem ht.1.le (Nat.factorial_pos n) hj))).trans hk

variable {D : Type} [Fintype D] (p : Test I D)

lemma terminal (ht : t ∈ Ioc 0 T) (hK : 0 ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ ω, (s.good t K).indicator (fun ω => p.value (s.X t ω)) ω ∂P) ≤
        (∫ ω, p.value (s.app t n.factorial K n.factorial ω) ∂P) + ε := by
  have hc : Continuous (fun y : Data I J => p.value y.1) := p.value_cont.comp continuous_fst
  filter_upwards [s.compare ht hK hc p.pos.le (fun _ => ⟨p.value_nn _,p.value_le _⟩) he] with n hn
  have hm := Nat.factorial_pos n
  refine hn _ le_rfl _ _ ((p.int_value _ (s.X_meas ⟨ht.1.le,ht.2⟩)).indicator
    (s.good_meas ht K)) (p.int_value _ ((s.app_meas K ht hm le_rfl).mono (F.le _) le_rfl)) ?_ ?_
  · intro ω _
    simp only [data,node_end t hm]
    refine le_trans ?_ (le_abs_self _)
    exact sub_le_sub (by
      by_cases hg : ω ∈ s.good t K
      · rw [Set.indicator_of_mem hg]
      · rw [Set.indicator_of_notMem hg]; exact p.value_nn _) le_rfl
  · intro ω ha
    rw [Set.indicator_of_notMem (show ω ∉ s.good t K from fun h => ha (mem_iInter.mp h n))]
    exact p.value_nn _

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

variable {D : Type} [Fintype D] (p : Test I D)

def cap (C : ℝ) (y : Data I J) := min C (p.cost y.1 y.2.1 y.2.2)

lemma cap_cont (C : ℝ) : Continuous (cap (J := J) p C) :=
  continuous_const.min p.cost_cont

lemma cap_bounds {C : ℝ} (hc : 0 ≤ C) (y : Data I J) : cap p C y ∈ Icc 0 C :=
  ⟨le_min hc (p.cost_nn ..),min_le_left ..⟩

lemma step_control (ht : t ∈ Ioc 0 T) (hK : 0 ≤ K) {C : ℝ} (hc : 0 ≤ C)
    (hB : ∀ y : Coeff I J, ‖y‖ ≤ K →
      p.error y.1 y.2 ≤ C ∧ ∀ x, p.cost x y.1 y.2 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j < n.factorial,
      (∫ ω, p.value (s.app t n.factorial K (j+1) ω) ∂P) -
        (∫ ω, p.value (s.app t n.factorial K j ω) ∂P) ≤
        dt t n.factorial * (∫ ω, cap p C (s.data (node t n.factorial j) ω) ∂P) +
        dt t n.factorial * (ε + dt t n.factorial * C) := by
  filter_upwards [s.compare ht hK (cap_cont p C) hc (cap_bounds p hc) he,
    ((dt_tendsto t).comp fact_large).eventually_le_const zero_lt_one] with n hn hd j hj
  have hm := Nat.factorial_pos n
  have hp : 0 ≤ dt t n.factorial := div_nonneg ht.1.le (by positivity)
  have mx := s.app_meas K ht hm hj.le
  have mb := s.cut_meas K ht hm hj.le
  have mx' := mx.mono (F.le _) le_rfl
  have mb' := mb.mono (F.le _) le_rfl
  have hw := s.dw_indep ht hm hj (mx.prodMk mb)
  have hs := p.step_int ⟨hp,hd⟩ mx' mb' (s.cut_bound hK j) (fun _ hy => (hB _ hy).1)
    (s.dw_law ht hm hj) hw
  simp_rw [s.app_succ]
  refine hs.trans ?_
  have hu := hn j hj.le _ _ (p.int_cost mx' mb' (s.cut_bound hK j))
    (s.bounded_int (cap_cont p C) (cap_bounds p hc) (nod ht hm hj.le))
  have hv := hu (by
    intro ω ha
    have h := (norm_snd_le (s.data (node t n.factorial j) ω)).trans (ha j le_rfl)
    change ‖s.B (node t n.factorial j) ω‖ ≤ K at h
    simp only [cut, Set.indicator_of_mem ha, cap, data, min_eq_right ((hB _ h).2 _)]
    exact le_abs_self _ |>.trans_eq (abs_sub_comm _ _)) (by
    intro ω ha
    rw [cut, Set.indicator_of_notMem ha]
    exact (p.cost_zero _).le.trans (cap_bounds p hc _).1)
  exact (add_le_add (mul_le_mul_of_nonneg_left hv hp) le_rfl).trans_eq (by ring)

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

variable {D : Type} [Fintype D] (p : Test I D)

lemma stopped (ht : t ∈ Ioc 0 T) (hK : 0 ≤ K) {C : ℝ} (hc : 0 ≤ C)
    (hB : ∀ y : Coeff I J, ‖y‖ ≤ K →
      p.error y.1 y.2 ≤ C ∧ ∀ x, p.cost x y.1 y.2 ≤ C) :
    (∫ ω, (s.good t K).indicator (fun ω => p.value (s.X t ω)) ω ∂P) ≤
      (∫ ω, p.value (s.X 0 ω) ∂P) + ∫ ω, s.acc t (cap p C) ω ∂P := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht' := ht.1
  let e := ε/(t+1)
  have he : 0 < e := div_pos hε (by positivity)
  let v := ∫ ω, p.value (s.X 0 ω) ∂P
  have hl := (s.acc_limit ht (cap_cont p C) (cap_bounds p hc)).2
  have hd := ((dt_tendsto t).comp fact_large).mul_const C
  have hu := ((hl.const_add v).add ((hd.const_add e).const_mul t)).add_const e
  rw [zero_mul, add_zero, add_assoc _ (t * e), ← add_one_mul, mul_div_cancel₀ _ (by positivity)] at hu
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hu ?_
  filter_upwards [s.step_control p ht hK hc hB he,s.terminal p ht hK he] with n hn hv
  have hm := Nat.factorial_pos n
  have hs := Finset.sum_le_sum (s := Finset.range n.factorial) fun j hj => hn j (Finset.mem_range.mp hj)
  rw [Finset.sum_range_sub (fun j => ∫ ω, p.value (s.app t n.factorial K j ω) ∂P),
    Finset.sum_add_distrib, ← s.sum_acc ht (cap_cont p C) (cap_bounds p hc) hm,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,← node,node_end t hm] at hs
  simp only [app0] at hs
  refine hv.trans (add_le_add ?_ le_rfl)
  dsimp only [v, Function.comp_apply]
  linarith

end System

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ mΩ} {T : ℝ}

namespace System
variable (s : System P F T I J)
variable {t : ℝ} {m : ℕ} {K : ℝ}

variable {D : Type} [Fintype D] (p : Test I D)

/-- Finite-dimensional upper test inequality. The majorant is needed only
on the actual paths and only for the positive part of the truncated cost. -/
lemma test_bound (ht : t ∈ Ioc 0 T) {G : ℝ → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => G u ω) (Icc 0 t))
    (hi : Integrable (fun ω => ∫ u in 0..t, G u ω) P)
    (hb : ∀ᵐ ω ∂P, ∀ u ∈ Icc 0 t, p.cost (s.X u ω) (s.B u ω).1 (s.B u ω).2 ≤ G u ω) :
    (∫ ω, p.value (s.X t ω) ∂P) ≤ (∫ ω, p.value (s.X 0 ω) ∂P) +
      ∫ ω, (∫ u in 0..t, G u ω) ∂P := by
  refine le_of_tendsto (s.good_limit ht (p.int_value _ (s.X_meas ⟨ht.1.le,ht.2⟩))) ?_
  refine Eventually.of_forall fun k => ?_
  obtain ⟨C,hC,hB⟩ := p.cost_bound J k
  refine (s.stopped p ht (Nat.cast_nonneg k) hC hB).trans (add_le_add le_rfl ?_)
  refine integral_mono_ae (s.acc_limit ht (cap_cont p C) (cap_bounds p hC)).1 hi ?_
  filter_upwards [s.paths_on ht.2,hc,hb] with ω hw h hg
  have hx := (cap_cont p C).comp_continuousOn (hw.1.prodMk hw.2)
  apply intervalIntegral.integral_mono_on ht.1.le
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1.le]; exact hx)
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1.le]; exact h)
  · exact fun u hu => (min_le_right ..).trans (hg u hu)

end System

end

/-! ## Finite shell coordinates and noise contractions -/

section

/- Shell algebra. The indices of finite vectors start at zero and represent
the physical shells 1,...,L. A coefficient of weight zero at L+1 retains the
flux through the last edge. -/
abbrev Shell := ℕ → ℝ
abbrev Block (L : ℕ) := Fin 3 × Fin L

def axes (x y : Shell) : Fin 3 → Shell := ![x,y,x-y]

def drift (q σ : ℝ) (x : Shell) (n : ℕ) :=
  let k := shellCoefficient q
  k (n-1) * x (n-1)^2 - k n * x n * x (n+1) -
    (σ^2/2)*(k (n-1)^2+k n^2)*x n

def cell (q σ : ℝ) (x : Shell) (i j : ℕ) :=
  (if i = j+1 then σ * shellCoefficient q i * x i else 0) -
    (if i = j then σ * shellCoefficient q (i+1) * x (i+2) else 0)

def blockX (L : ℕ) (x y : Shell) (i : Block L) := axes x y i.1 (i.2.val+1)
def blockB (L : ℕ) (q σ : ℝ) (x y : Shell) : Coeff (Block L) (Fin L) :=
  (blockX L (drift q σ x) (drift q σ y),
    fun i j => cell q σ (axes x y i.1) i.2.val j.val)

lemma k0 (q : ℝ) : shellCoefficient q 0 = 0 := by simp [shellCoefficient]
lemma ks (q : ℝ) (i : ℕ) : shellCoefficient q (i+1) = q^(i+1) := by simp [shellCoefficient]

lemma sum_shift {f : ℕ → ℝ} {L : ℕ} (h0 : f 0 = 0) (hL : f L = 0) :
    (∑ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range L, f (i+1) := by
  have h := Finset.sum_range_succ f L
  rwa [Finset.sum_range_succ', h0, hL, add_zero, add_zero, eq_comm] at h

lemma lower_slot {i L : ℕ} (hi : i < L) (a : ℝ) (ha : i = 0 → a = 0) (z : Shell) :
    (∑ j ∈ Finset.range L, (if i = j+1 then a else 0)*z (j+1)) = a*z i := by
  cases i with
  | zero => simp [ha rfl]
  | succ i =>
    simp only [Nat.succ.injEq, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

end

section

variable {L : ℕ} (q σ : ℝ) (x : Shell)

lemma cell_row (i : Fin L) (z : Shell) :
    row (fun j : Fin L => cell q σ x i j) (fun j => z (j.val+1)) =
    σ * shellCoefficient q i * x i * z i -
      σ * shellCoefficient q (i.val+1) * x (i.val+2) * z (i.val+1) := by
  rw [row, Fin.sum_univ_eq_sum_range (fun j => cell q σ x i j * z (j+1))]
  simp only [cell, sub_mul, Finset.sum_sub_distrib]
  rw [lower_slot i.isLt _ (by intro h; simp [h,k0])]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range, i.isLt, if_true]

lemma cell_sub (y : Shell) (i j : ℕ) :
    cell q σ (x-y) i j = cell q σ x i j - cell q σ y i j := by
  unfold cell
  simp only [Pi.sub_apply]
  split_ifs <;> ring

lemma cell_var (i : Fin L) :
    (∑ j : Fin L, cell q σ x i j ^ 2) =
    (σ * shellCoefficient q i * x i)^2 +
      (σ * shellCoefficient q (i.val+1) * x (i.val+2))^2 := by
  have h (j : ℕ) : cell q σ x i j ^ 2 =
      (if i.val = j+1 then (σ*shellCoefficient q i*x i)^2 else 0) * (1:ℝ) +
      (if i.val = j then (σ*shellCoefficient q (i.val+1)*x (i.val+2))^2 else 0) := by
    unfold cell
    split_ifs <;> first | omega | ring
  rw [Fin.sum_univ_eq_sum_range (fun j => cell q σ x i j ^ 2)]
  simp only [h, Finset.sum_add_distrib]
  rw [lower_slot i.isLt _ (by intro e; simp [e,k0]) (fun _ => 1), mul_one,
    Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr i.isLt)]

end

section

variable {L : ℕ} (q σ : ℝ) (x : Shell)

def pairNoise (q σ : ℝ) (w x : Shell) (j : ℕ) :=
  σ * shellCoefficient q j * (w j - w (j+1)) * x j * x (j+1)

lemma cell_trans (w : Shell) (hw : w (L+1) = 0) (j : Fin L) :
    (∑ i : Fin L, w (i.val+1)*x (i.val+1)*cell q σ x i j) =
      -pairNoise q σ w x (j.val+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => w (i+1)*x (i+1)*cell q σ x i j)]
  simp only [cell, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, if_pos j.isLt, pairNoise]
  split
  · ring
  · rw [show j.val+2=L+1 by omega,show j.val+1=L by omega,hw]
    ring

structure Gauge where
  w : Shell
  nn : ∀ i, 0 ≤ w i
  c : ℝ
  pos : 0 < c

namespace Gauge
variable (a : Gauge)

def lift (L : ℕ) (d : Fin 3) : Weight (Block L) where
  w i := if i.1 = d then a.w (i.2.val+1) else 0
  nn i := by split <;> first | exact a.nn _ | exact le_rfl
  c := a.c
  pos := a.pos

lemma select (d : Fin 3) (f : Block L → ℝ) :
    (∑ i, (a.lift L d).w i * f i) = ∑ i : Fin L, a.w (i.val+1) * f (d,i) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single d]
  · simp [lift]
  · intro j _ h
    simp [lift,h]
  · simp

def S (L : ℕ) (x : Shell) :=
  a.c + ∑ i ∈ Finset.range L, a.w (i+1) * x (i+1)^2

lemma ge (L : ℕ) (x : Shell) : a.c ≤ a.S L x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_nonneg (a.nn _) (sq_nonneg _))

lemma positive (L : ℕ) (x : Shell) : 0 < a.S L x := a.pos.trans_le (a.ge ..)

lemma den_eq (L : ℕ) (d : Fin 3) (x y : Shell) :
    (a.lift L d).den (blockX L x y) = a.S L (axes x y d) := by
  rw [Weight.den,sqn,a.select]
  exact congrArg (a.c + ·) (Fin.sum_univ_eq_sum_range (fun i =>
    a.w (i+1) * axes x y d (i+1)^2) L)

end Gauge

end

section

def component (q σ : ℝ) (w x b : Shell) (j : ℕ) :=
  2 * w j * x j * b j + w j * ((σ*shellCoefficient q (j-1)*x (j-1))^2 +
    (σ*shellCoefficient q j*x (j+1))^2)

namespace Gauge
variable (a : Gauge) {L : ℕ} (q σ : ℝ) (x y : Shell)

lemma trans_eq (hw : a.w (L+1) = 0) (d : Fin 3) :
    rowVar (trans (a.lift L d).w (blockX L x y) (blockB L q σ x y).2) =
      ∑ j ∈ Finset.range L, pairNoise q σ a.w (axes x y d) (j+1)^2 := by
  rw [rowVar, ← Fin.sum_univ_eq_sum_range (fun j => pairNoise q σ a.w (axes x y d) (j+1)^2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [trans, mul_assoc ((a.lift L d).w _) (blockX _ _ _ _), a.select]
  simp only [← mul_assoc, blockX, blockB]
  rw [cell_trans q σ _ _ hw, neg_sq]

lemma comp_eq (L : ℕ) (d : Fin 3) :
    2 * dot (a.lift L d).w (blockX L x y) (blockB L q σ x y).1 +
        energyRate (a.lift L d).w (blockB L q σ x y).2 =
      ∑ i ∈ Finset.range L, component q σ a.w (axes x y d)
        (axes (drift q σ x) (drift q σ y) d) (i+1) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    component q σ a.w (axes x y d) (axes (drift q σ x) (drift q σ y) d) (i+1))]
  simp only [dot, energyRate, mul_assoc ((a.lift L d).w _) (blockX _ _ _ _), a.select,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [blockB, blockX, rowVar, cell_var, component, Nat.add_sub_cancel]
  ring

def G (L : ℕ) (q σ : ℝ) (x b : Shell) :=
  (∑ i ∈ Finset.range L, component q σ a.w x b (i+1)) / a.S L x -
  (∑ i ∈ Finset.range L, pairNoise q σ a.w x (i+1)^2) / (4 * a.S L x ^ 2)

lemma rate_eq (hw : a.w (L+1) = 0) (d : Fin 3) :
    (a.lift L d).rate (blockX L x y) (blockB L q σ x y).1 (blockB L q σ x y).2 =
      a.G L q σ (axes x y d) (axes (drift q σ x) (drift q σ y) d) := by
  rw [Weight.rate,a.comp_eq,a.trans_eq q σ x y hw,a.den_eq]
  rfl

end Gauge

end

/-! ## The joint projection satisfies the finite system hypotheses -/

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

def point (a : ShellProcess Ω) (t : ℝ) (ω : Ω) : Shell := fun i => a i t ω
def drives (L : ℕ) (W : ShellProcess Ω) (t : ℝ) (ω : Ω) (j : Fin L) := W (j.val+1) t ω

lemma pi_meas {E I : Type*} {m : MeasurableSpace E} {f : E → I → ℝ}
    (h : ∀ i, Measurable[m] (fun ω => f ω i)) : Measurable[m] f :=
  measurable_pi_lambda _ h

lemma drives_m (hW : AreBrownianDrivers P F T W) (L : ℕ) (ht : t ∈ Icc 0 T) :
    Measurable[F t] (drives L W t) :=
  pi_meas fun _ => hW.1 _ t ht

lemma drives_law (hW : AreBrownianDrivers P F T W) (L : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hlt : s < t) :
    StepLaw P (t-s) (fun ω => drives L W t ω - drives L W s ω) := by
  obtain ⟨hi,hl,_⟩ := hW.2.2 s hs t ht hlt
  exact stepLaw_mk (sub_nonneg.mpr hlt.le)
    (((drives_m hW L ht).mono (F.le t) le_rfl).sub ((drives_m hW L hs).mono (F.le s) le_rfl))
    (fun j => hl j) (fun i j hij => hi.indepFun (fun he => hij (Fin.ext he)))

lemma drives_fresh (hW : AreBrownianDrivers P F T W) (L : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hlt : s < t) :
    Indep (F s) (MeasurableSpace.comap (fun ω => drives L W t ω - drives L W s ω)
      (inferInstance : MeasurableSpace (Fin L → ℝ))) P := by
  have hm : Measurable (fun v : ℕ → ℝ => fun j : Fin L => v j.val) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  refine indep_of_indep_of_le_right (hW.2.2 s hs t ht hlt).2.2 ?_
  have h := MeasurableSpace.comap_mono (g := fun ω n => W (n+1) t ω - W (n+1) s ω) hm.comap_le
  rw [MeasurableSpace.comap_comp] at h
  exact h

lemma point_m (ha : IsSolution P F T q σ W u a) (ht : t ∈ Icc 0 T) :
    Measurable[F t] (point a t) :=
  pi_meas fun _ => ha.2.1 _ _ ht

lemma point_c (ha : IsSolution P F T q σ W u a) :
    ∀ᵐ ω ∂P, ContinuousOn (fun r => point a r ω) (Icc 0 T) := by
  filter_upwards [ha.2.2.1] with ω h
  exact continuousOn_pi.mpr h.1

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma drift_c (q σ : ℝ) : Continuous (drift q σ) := by
  refine continuous_pi fun i => ?_
  unfold drift
  fun_prop

lemma axes_c (d : Fin 3) : Continuous (fun p : Shell × Shell => axes p.1 p.2 d) := by
  fin_cases d
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.sub continuous_snd

lemma blockX_c (L : ℕ) : Continuous (fun p : Shell × Shell => blockX L p.1 p.2) :=
  continuous_pi fun i => (continuous_apply _).comp (axes_c i.1)

lemma blockB_c (L : ℕ) (q σ : ℝ) :
    Continuous (fun p : Shell × Shell => blockB L q σ p.1 p.2) := by
  have h := drift_c q σ
  refine Continuous.prodMk ((blockX_c L).comp (h.prodMap h)) ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hu := axes_c i.1
  unfold cell
  split_ifs <;> fun_prop

lemma from_initial (ha : IsSolution P F T q σ W u a) (hT : 0 ≤ T) (hu : u 0 = 0) :
    ∀ᵐ ω ∂P, point a 0 ω = u := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  simp only [funext_iff,ae_all_iff,point]
  intro i
  by_cases hi : i = 0
  · subst i
    filter_upwards [ha.2.2.1] with ω hw
    exact (hw.2 0 ht).1.trans hu.symm
  obtain ⟨k,_,hk⟩ := (ha.2.2.2.1 i (Nat.pos_of_ne_zero hi) 0 ht).exists_seq_tendsto_ae
  filter_upwards [hk] with ω hw
  have hz : (fun n => noiseSum q σ W a i 0 (k n) ω) = fun _ => 0 := by
    funext n
    simp [noiseSum]
  rw [hz, intervalIntegral.integral_same,sub_zero] at hw
  exact sub_eq_zero.mp (tendsto_nhds_unique hw tendsto_const_nhds)

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

def incr (W : ShellProcess Ω) (t : ℝ) (m j : ℕ) (ω : Ω) : Shell :=
  fun n => W n (node t m (j+1)) ω - W n (node t m j) ω

def trial (q σ : ℝ) (W a : ShellProcess Ω) (i : Fin L) (t : ℝ) (m : ℕ) (ω : Ω) :=
  a (i.val+1) 0 ω + ∑ j ∈ Finset.range m, (dt t m * itoDrift q σ a (i.val+1) (node t m j) ω +
    row (fun k : Fin L => cell q σ (point a (node t m j) ω) i k)
      (fun k => incr W t m j ω (k.val+1)))

lemma trial_eq (q σ : ℝ) (W a : ShellProcess Ω) (i : Fin L) (t : ℝ) (m : ℕ) (ω : Ω) :
    trial q σ W a i t (m+1) ω = a (i.val+1) 0 ω +
      (riemann t (m+1) (fun r => itoDrift q σ a (i.val+1) r ω) +
        noiseSum q σ W a (i.val+1) t m ω) := by
  simp only [trial,Finset.sum_add_distrib,cell_row]
  simp only [riemann,noiseSum, Nat.add_sub_cancel,
    incr,point,node,dt]

lemma trial_m (hW : AreBrownianDrivers P F T W)
    (ha : IsSolution P F T q σ W u a) (ht : t ∈ Ioc 0 T) (i : Fin L) (m : ℕ) :
    Measurable (trial q σ W a i t (m+1)) := by
  have h0 := (ha.2.1 (i.val+1) 0 ⟨le_rfl,ht.1.le.trans ht.2⟩).mono (F.le 0) le_rfl
  refine h0.add (Finset.measurable_fun_sum _ fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have h1 := System.nod ht (Nat.succ_pos m) hj'.le
  have h2 := System.nod ht (Nat.succ_pos m) hj'
  have hx := (point_m ha h1).mono (F.le _) le_rfl
  have hd := (measurable_pi_apply (i.val+1)).comp ((drift_c q σ).measurable.comp hx)
  refine (measurable_const.mul hd).add (Finset.measurable_fun_sum _ fun k _ => ?_)
  have hw := ((hW.1 k _ h2).mono (F.le _) le_rfl).sub ((hW.1 k _ h1).mono (F.le _) le_rfl)
  refine Measurable.mul ?_ hw
  dsimp only [cell]
  split_ifs <;> fun_prop

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

set_option maxHeartbeats 500000 in
lemma trial_lim (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0)
    (ha : IsSolution P F T q σ W u a) (ht : t ∈ Ioc 0 T) (i : Fin L) :
    Tendsto (fun m => ∫ ω, bd (trial q σ W a i t m ω) (a (i.val+1) t ω) ∂P)
      atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨v,hv,hw⟩ := ((ha.2.2.2.1 (i.val+1) (Nat.succ_pos _) t
    ⟨ht.1.le,ht.2⟩).comp hk).exists_seq_tendsto_ae
  have hy := (ha.2.1 (i.val+1) t ⟨ht.1.le,ht.2⟩).mono (F.le _) le_rfl
  refine ⟨v,bd_limit (x := fun m => trial q σ W a i t (k (v m)+1))
    (y := fun _ => a (i.val+1) t) (w := a (i.val+1) t)
    (fun _ => trial_m hW ha ht _ _) (fun _ => hy) ?_
    (Eventually.of_forall fun _ => tendsto_const_nhds)⟩
  filter_upwards [point_c ha, from_initial ha (ht.1.le.trans ht.2) hu,hw] with ω hx h0 hz
  have hc : ContinuousOn (fun r => itoDrift q σ a (i.val+1) r ω) (Icc 0 t) :=
    ((continuous_apply (i.val+1)).comp (drift_c q σ)).comp_continuousOn
      (hx.mono (Icc_subset_Icc le_rfl ht.2))
  have hd := (riemann_limit ht.1.le hc).comp
    ((tendsto_add_atTop_nat 1).comp (hk.comp hv.tendsto_atTop))
  have h := (hd.add hz).const_add (a (i.val+1) 0 ω)
  have h' : a (i.val+1) 0 ω = u (i.val+1) := congrFun h0 _
  rw [show a (i.val+1) 0 ω + ((∫ s in 0..t, itoDrift q σ a (i.val+1) s ω) +
      (a (i.val+1) t ω - u (i.val+1) - ∫ s in 0..t, itoDrift q σ a (i.val+1) s ω)) =
      a (i.val+1) t ω by rw [h']; ring] at h
  simp only [trial_eq]
  simp only [Function.comp_apply] at h
  exact h

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

def sample (L : ℕ) (a b : ShellProcess Ω) (t : ℝ) (ω : Ω) := blockX L (point a t ω) (point b t ω)
def coeff (L : ℕ) (q σ : ℝ) (a b : ShellProcess Ω) (t : ℝ) (ω : Ω) :=
  blockB L q σ (point a t ω) (point b t ω)

def blockTrial (q σ : ℝ) (W a b : ShellProcess Ω) (i : Block L) (t : ℝ) (m : ℕ) (ω : Ω) :=
  sample L a b 0 ω i + ∑ j ∈ Finset.range m,
    (dt t m * (coeff L q σ a b (node t m j) ω).1 i +
      row ((coeff L q σ a b (node t m j) ω).2 i)
        (drives L W (node t m (j+1)) ω - drives L W (node t m j) ω))

lemma block_trial_sub (q σ : ℝ) (W a b : ShellProcess Ω) (i : Fin L) (t : ℝ) (m : ℕ) (ω : Ω) :
    blockTrial q σ W a b (2,i) t m ω =
      trial q σ W a i t m ω - trial q σ W b i t m ω := by
  unfold blockTrial trial
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_add_comm,← mul_sub]
  congr 1
  rw [row,row,row,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul]
  exact congrArg (· * incr W t m j ω (k.val+1))
    (cell_sub q σ (point a (node t m j) ω) (point b (node t m j) ω) i k)

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma block_trial_lim (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0)
    (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b)
    (ht : t ∈ Ioc 0 T) (i : Block L) :
    Tendsto (fun m => ∫ ω, bd (blockTrial q σ W a b i t m ω)
      (sample L a b t ω i) ∂P) atTop (𝓝 0) := by
  rcases i with ⟨d,i⟩
  have hx := trial_lim hW hu ha ht i
  have hy := trial_lim hW hu hb ht i
  fin_cases d
  · exact hx
  · exact hy
  · have hh := hx.add hy
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => integral_nonneg (fun _ => bd_nn ..)) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hx1 := trial_m hW ha ht i k
    have hy1 := trial_m hW hb ht i k
    have hx2 := (ha.2.1 (i.val+1) t ⟨ht.1.le,ht.2⟩).mono (F.le t) le_rfl
    have hy2 := (hb.2.1 (i.val+1) t ⟨ht.1.le,ht.2⟩).mono (F.le t) le_rfl
    have h1 := int_bd (P := P) hx1 hx2
    have h2 := int_bd (P := P) hy1 hy2
    erw [← integral_add h1 h2]
    simp only [Fin.zero_eta, Fin.reduceFinMk, block_trial_sub]
    exact integral_mono (int_bd (hx1.sub hy1) (hx2.sub hy2)) (h1.add h2)
      (fun _ => bd_sub ..)

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma at_shells {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {f : Shell × Shell → E} (hc : Continuous f)
    {A : Type*} {m : MeasurableSpace A} {x y : A → Shell} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => f (x ω,y ω)) :=
  hc.measurable.comp (hx.prodMk hy)

lemma along {E : Type} [TopologicalSpace E] {f : Shell × Shell → E} (hc : Continuous f)
    {x y : ℝ → Shell} (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (fun t => f (x t,y t)) (Icc 0 T) :=
  hc.comp_continuousOn (hx.prodMk hy)

lemma proj_path (L : ℕ) (ha : IsSolution P F T q σ W u a)
    (hb : IsSolution P F T q σ W u b) : ∀ᵐ ω ∂P,
    ContinuousOn (fun t => sample L a b t ω) (Icc 0 T) ∧
      ContinuousOn (fun t => coeff L q σ a b t ω) (Icc 0 T) := by
  filter_upwards [point_c ha,point_c hb] with ω hx hy
  unfold sample coeff
  exact ⟨along (blockX_c L) hx hy, along (blockB_c L q σ) hx hy⟩

/-- Joint finite projections of both solutions and of their difference.
The coefficients still use the actual next shell. -/
def projected (L : ℕ) (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0)
    (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b) :
    System P F T (Block L) (Fin L) where
  X := sample L a b
  B := coeff L q σ a b
  W := drives L W
  mx _ ht := at_shells (blockX_c L) (point_m ha ht) (point_m hb ht)
  mb _ ht := at_shells (blockB_c L q σ) (point_m ha ht) (point_m hb ht)
  mw _ ht := drives_m hW L ht
  law _ hs _ ht hst := drives_law hW L hs ht hst
  fresh _ hs _ ht hst := drives_fresh hW L hs ht hst
  paths := proj_path L ha hb
  sums _ ht i := block_trial_lim hW hu ha hb ht i

end

/-! ## Edge identities and the single-solution estimate -/

section

/- Regroup the two contributions of each edge before estimating them.
U and V are the two quadratic factors in the transport. -/
def driftUV (q σ : ℝ) (x U V : Shell) (j : ℕ) :=
  let k := shellCoefficient q
  k (j-1) * U (j-1) - k j * V j - σ^2/2 * (k (j-1)^2 + k j^2) * x j

def flux (q : ℝ) (w : Shell) (j : ℕ) :=
  shellCoefficient q j ^ 2 * (w j - w (j+1))

def transport (q : ℝ) (w x U V : Shell) (j : ℕ) :=
  2 * shellCoefficient q j * (w (j+1) * x (j+1) * U j - w j * x j * V j)

def incoming (q σ : ℝ) (w x U : Shell) (j : ℕ) :=
  w (j+1) * (2 * x (j+1) * shellCoefficient q j * U j +
    σ^2 * shellCoefficient q j ^ 2 * (x j^2 - x (j+1)^2))

def edge (q σ : ℝ) (w x U V : Shell) (j : ℕ) :=
  transport q w x U V j + σ^2 * flux q w j * (x (j+1)^2 - x j^2)

lemma pair_identity (q σ : ℝ) (w x U V : Shell) (i : ℕ) :
    component q σ w x (driftUV q σ x U V) (i+1) =
      edge q σ w x U V (i+1) + (incoming q σ w x U i - incoming q σ w x U (i+1)) := by
  simp only [component, driftUV, edge, transport, flux, incoming, Nat.add_sub_cancel]
  ring

lemma pair_sum {L : ℕ} (q σ : ℝ) (w x U V : Shell) (hw : w (L+1) = 0) :
    (∑ i ∈ Finset.range L, component q σ w x (driftUV q σ x U V) (i+1)) =
      ∑ i ∈ Finset.range L, edge q σ w x U V (i+1) := by
  simp only [pair_identity, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_shift (f := incoming q σ w x U) (by simp [incoming,k0]) (by simp [incoming,hw]),
    sub_self, add_zero]

lemma drift_difference (q σ : ℝ) (x y : Shell) :
    drift q σ x - drift q σ y =
      driftUV q σ (x-y) (fun j => (x j-y j)*(x j+y j))
        (fun j => (x j-y j)*x (j+1) + y j*(x (j+1)-y (j+1))) := by
  funext j
  simp only [driftUV,drift,Pi.sub_apply]
  ring

end

section

def gain (q : ℝ) (w : Shell) (j : ℕ) := flux q w j - flux q w (j-1)

lemma flux_sum (q : ℝ) (w x : Shell) (L : ℕ) :
    (∑ i ∈ Finset.range L, flux q w (i+1) * (x (i+2)^2 - x (i+1)^2)) =
      flux q w L * x (L+1)^2 - ∑ i ∈ Finset.range L, gain q w (i+1) * x (i+1)^2 := by
  induction L with
  | zero => simp [flux,k0]
  | succ i ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, gain, Nat.add_sub_cancel]
    ring

def work (q σ : ℝ) (w x U V : Shell) (S : ℝ) (j : ℕ) :=
  transport q w x U V j / S - pairNoise q σ w x j ^ 2 / (4*S^2)

lemma Gauge.by_edges (a : Gauge) {L : ℕ} (q σ : ℝ) (x U V : Shell)
    (hw : a.w (L+1) = 0) :
    a.G L q σ x (driftUV q σ x U V) =
      (∑ i ∈ Finset.range L, work q σ a.w x U V (a.S L x) (i+1)) +
        σ^2 * (flux q a.w L * x (L+1)^2 -
          ∑ i ∈ Finset.range L, gain q a.w (i+1)*x (i+1)^2) / a.S L x := by
  rw [Gauge.G,pair_sum q σ _ _ _ _ hw]
  simp only [edge, work, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, mul_assoc (σ^2), ← Finset.mul_sum, flux_sum]
  ring

end

section

def mass (L : ℕ) (x : Shell) := ∑ i ∈ Finset.range L, x (i+1)^2
def em (x y : Shell) (n : ℕ) := x n ^ 2 + y n ^ 2
def M (L : ℕ) (x y : Shell) := mass L x + mass L y

lemma mass_nn (L : ℕ) (x : Shell) : 0 ≤ mass L x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma em_nn (x y : Shell) (n : ℕ) : 0 ≤ em x y n := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma M_nn (L : ℕ) (x y : Shell) : 0 ≤ M L x y := add_nonneg (mass_nn ..) (mass_nn ..)

lemma square_pay {σ : ℝ} (hs : σ ≠ 0) (a b : ℝ) :
    -2*b*a - (σ*b)^2/4 ≤ 4/σ^2*a^2 := by
  have he : 0 < σ^2 := sq_pos_of_ne_zero hs
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  nlinarith [sq_nonneg (σ^2*b + 4*a)]

lemma work_single (q : ℝ) {σ : ℝ} (hs : σ ≠ 0) (w x : Shell) (S : ℝ) (j : ℕ) :
    work q σ w x (fun i => x i^2) (fun i => x i * x (i+1)) S j ≤ 4/σ^2*x j^2 := by
  refine le_trans (le_of_eq ?_) (square_pay hs (x j)
    (shellCoefficient q j * (w j-w (j+1)) * x j * x (j+1) / S))
  unfold work transport pairNoise
  ring

lemma Gauge.single (a : Gauge) {L : ℕ} (q : ℝ) {σ : ℝ} (hs : σ ≠ 0)
    (x : Shell) (hw : a.w (L+1) = 0) :
    a.G L q σ x (drift q σ x) ≤ 4/σ^2*mass L x +
        σ^2 * (flux q a.w L * x (L+1)^2 -
          ∑ i ∈ Finset.range L, gain q a.w (i+1)*x (i+1)^2) / a.S L x := by
  have h := a.by_edges q σ x (fun i => x i^2) (fun i => x i*x (i+1)) hw
  rw [show drift q σ x = driftUV q σ x (fun i => x i^2) (fun i => x i*x (i+1)) by
    funext j; simp only [drift,driftUV]; ring]
  rw [h,mass,Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ => work_single q hs _ _ _ _) le_rfl

end

section

/-- Interior dissipation coefficient, and the two slopes of the
single-solution weight. The tail has constant flux, independently of L. -/
def alpha (q : ℝ) := (1-q⁻¹)^2
def diss (q σ : ℝ) := σ^2 * alpha q

def tail (q : ℝ) (n j : ℕ) :=
  if j ≤ n then 1/q^j else q^n / (q^j)^2

def refFlux (q : ℝ) (n j : ℕ) :=
  if j < n then (1-q⁻¹)*q^j else (1-(q⁻¹)^2)*q^n

variable {q σ : ℝ} {n L j : ℕ}

lemma slope_pos (hq : 1 < q) : 0 < 1-q⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)

lemma alpha_pos (hq : 1 < q) : 0 < alpha q := pow_pos (slope_pos hq) _
lemma diss_pos (hq : 1 < q) (hs : σ ≠ 0) : 0 < diss q σ :=
  mul_pos (sq_pos_of_ne_zero hs) (alpha_pos hq)

lemma tail_far (hq : 1 < q) (hj : n ≤ j) : tail q n j = q^n / (q^j)^2 := by
  have hp : 0 < q := by linarith
  unfold tail
  split
  · rw [show j=n by omega]
    field_simp
  · rfl

lemma tail_nn (hq : 1 < q) (n j : ℕ) : 0 ≤ tail q n j := by
  have hp : 0 < q := by linarith
  unfold tail
  split <;> positivity

lemma tail_le (hq : 1 < q) (n j : ℕ) : tail q n j ≤ 1 := by
  have hp : 0 < q := by linarith
  unfold tail
  split
  · exact div_le_one_of_le₀ (one_le_pow₀ hq.le) (by positivity)
  · rw [← pow_mul]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ hq.le (by omega)) (by positivity)

def outer (hq : 1 < q) (n L : ℕ) : Gauge where
  w i := if i ≤ L then tail q n i else 0
  nn i := by split; exact tail_nn hq ..; exact le_rfl
  c := 1
  pos := zero_lt_one

lemma outer_end (hq : 1 < q) (n L : ℕ) : (outer hq n L).w (L+1) = 0 := by simp [outer]

lemma outer_last (hq : 1 < q) (hn : 0 < n) (hL : n ≤ L) :
    flux q (outer hq n L).w L = q^n := by
  have hp : 0 < q := by linarith
  rw [flux,outer_end,sub_zero]
  simp only [outer,shellCoefficient,if_neg (hn.trans_le hL).ne',if_pos le_rfl,tail_far hq hL]
  field_simp

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma tail_flux (hq : 1 < q) (n j : ℕ) :
    (q^j)^2 * (tail q n j - tail q n (j+1)) = refFlux q n j := by
  have hp : 0 < q := by linarith
  by_cases h : j < n
  · rw [tail,tail,refFlux,if_pos h,if_pos h.le,if_pos (show j+1 ≤ n from h),pow_succ]
    field_simp
    ring
  · rw [tail_far hq (le_of_not_gt h),tail_far hq (by omega : n ≤ j+1),refFlux,if_neg h,pow_succ]
    field_simp
    ring

lemma refFlux_nn (hq : 1 < q) (n j : ℕ) : 0 ≤ refFlux q n j := by
  have hp : 0 < q := by linarith
  have hi : 0 < q⁻¹ := by positivity
  have ha := slope_pos hq
  unfold refFlux
  split
  · positivity
  · exact mul_nonneg (by nlinarith) (by positivity)

lemma outer_prev (hq : 1 < q) (n : ℕ) (hj : j < L) :
    flux q (outer hq n L).w j ≤ refFlux q n j := by
  by_cases he : j = 0
  · subst j
    simpa [flux,k0] using refFlux_nn hq n 0
  simp only [flux,outer,shellCoefficient,if_neg he,if_pos hj.le,
    if_pos (show j+1 ≤ L from hj),tail_flux hq,le_refl]

lemma outer_next (hq : 1 < q) (hn : 0 < n) (hL : n ≤ L) (hj : j < L) :
    refFlux q n (j+1) ≤ flux q (outer hq n L).w (j+1) := by
  have hp : 0 < q := by linarith
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ L from hj) with he|hl
  · rw [he,outer_last hq hn hL,refFlux,if_neg (by omega : ¬ L < n)]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (sq_nonneg _))
  · simp only [flux,outer,ks,if_pos hl.le,if_pos (show j+1+1 ≤ L from hl),tail_flux hq,le_refl]

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma refFlux_up (hq : 1 < q) (hj : j < n) :
    alpha q * q^(j+1) ≤ refFlux q n (j+1) - refFlux q n j := by
  have hp : 0 < q := by linarith
  have h1 : (1-q⁻¹) * q^(j+1) ≤ refFlux q n (j+1) := by
    unfold refFlux
    split
    · exact le_rfl
    · rw [show j+1=n by omega]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hi : 0 < q⁻¹ := by positivity
      nlinarith [slope_pos hq]
  rw [show refFlux q n j = (1-q⁻¹)*q^j from if_pos hj]
  refine le_trans (le_of_eq ?_) (sub_le_sub h1 le_rfl)
  rw [alpha,pow_succ]
  field_simp
  ring

lemma outer_gain (hq : 1 < q) (hn : 0 < n) (hL : n ≤ L) (hj : j < L) :
    0 ≤ gain q (outer hq n L).w (j+1) ∧
    (j < n → alpha q * q^(j+1) ≤ gain q (outer hq n L).w (j+1)) := by
  have hp : 0 < q := by linarith
  have h : refFlux q n (j+1) - refFlux q n j ≤ gain q (outer hq n L).w (j+1) := by
    rw [gain,Nat.add_sub_cancel]
    exact sub_le_sub (outer_next hq hn hL hj) (outer_prev hq _ hj)
  refine ⟨le_trans ?_ h, fun hh => (refFlux_up hq hh).trans h⟩
  by_cases h' : j < n
  · exact (mul_nonneg (alpha_pos hq).le (by positivity)).trans (refFlux_up hq h')
  · simp [refFlux,h',show ¬ j+1 < n by omega]

lemma outer_payment (hq : 1 < q) (hn : 0 < n) (hL : n ≤ L) (x : Shell) :
    alpha q * q^n * x n^2 ≤
      ∑ i ∈ Finset.range L, gain q (outer hq n L).w (i+1) * x (i+1)^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu := (outer_gain hq hn hL (show j < L from hL)).2 (Nat.lt_succ_self _)
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun i => gain q (outer hq (j+1) L).w (i+1) * x (i+1)^2)
      (fun i hi => mul_nonneg (outer_gain hq hn hL (Finset.mem_range.mp hi)).1 (sq_nonneg _))
      (Finset.mem_range.mpr hL))

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma outer_one (hq : 1 < q) (n L : ℕ) (x : Shell) :
    1 ≤ (outer hq n L).S L x := (outer hq n L).ge _ _

lemma outer_est (hq : 1 < q) (hs : σ ≠ 0) (hn : 0 < n) (hL : n ≤ L)
    (x : Shell) (hh : (outer hq n L).S L x ≤ Real.exp (R+1)) :
    (outer hq n L).G L q σ x (drift q σ x) ≤
      4/σ^2 * mass L x + σ^2 * q^n * x (L+1)^2 -
        diss q σ / Real.exp (R+1) * q^n * x n^2 := by
  have hp : 0 < q := by linarith
  have ha := alpha_pos hq
  have he := outer_one hq n L x
  have h0 := (outer hq n L).positive L x
  refine ((outer hq n L).single q hs x (outer_end hq n L)).trans ?_
  rw [outer_last hq hn hL,mul_sub,sub_div,add_sub_assoc]
  refine add_le_add le_rfl (sub_le_sub ?_ ?_)
  · rw [mul_assoc (σ^2)]
    exact div_le_self (by positivity) he
  · calc
      _ = σ^2 * (alpha q * q^n * x n^2) / Real.exp (R+1) := by unfold diss; ring
      _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) h0 hh).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (outer_payment hq hn hL x)
          (sq_nonneg σ)) h0.le)

end

/-! ## Transport and dissipation for the difference -/

section

variable {q σ ε R : ℝ} {n L j : ℕ}

/-- Linear taper on the reciprocal shell frequency. -/
def ramp (n j : ℕ) := ((n-j : ℕ) : ℝ) / (n:ℝ)
def inner (hq : 1 < q) (he : 0 < ε) (n : ℕ) : Gauge where
  w i := ramp n i / q^i
  nn i := by
    have hp : 0 < q := by linarith
    unfold ramp
    positivity
  c := ε
  pos := he

def energy (q : ℝ) (w : Shell) (i : ℕ) := shellCoefficient q i ^ 2 * w i
def pay (q σ : ℝ) := diss q σ / 8

lemma pay_pos (hq : 1 < q) (hs : σ ≠ 0) : 0 < pay q σ :=
  div_pos (diss_pos hq hs) (by norm_num)

lemma ramp_nn (n j : ℕ) : 0 ≤ ramp n j := by unfold ramp; positivity
lemma ramp_stop (hj : n ≤ j) : ramp n j = 0 := by simp [ramp,Nat.sub_eq_zero_of_le hj]
lemma ramp_step (hj : j < n) : ramp n j = ramp n (j+1) + 1/(n:ℝ) := by
  unfold ramp
  rw [show n-j = n-(j+1)+1 by omega,Nat.cast_add,Nat.cast_one,add_div]

lemma ramp_double (hj : j+1 < n) : ramp n j ≤ 2 * ramp n (j+1) := by
  have hh : 1/(n:ℝ) ≤ ramp n (j+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ n-(j+1) by omega)) (by positivity)
  rw [ramp_step (by omega : j < n)]
  linarith

lemma inner_mon (hq : 1 < q) (he : 0 < ε) (n j : ℕ) :
    (inner hq he n).w (j+1) ≤ (inner hq he n).w j := by
  have hp : 0 < q := by linarith
  have hr : ramp n (j+1) ≤ ramp n j :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show n-(j+1) ≤ n-j by omega)) (by positivity)
  exact (div_le_div_of_nonneg_right hr (by positivity : 0 ≤ q^(j+1))).trans
    (div_le_div_of_nonneg_left (ramp_nn ..) (by positivity)
      (pow_le_pow_right₀ hq.le (Nat.le_succ _)))

lemma inner_stop (hq : 1 < q) (he : 0 < ε) (hj : n ≤ j) :
    (inner hq he n).w j = 0 := by simp [inner,ramp_stop hj]

lemma inner_zero (hq : 1 < q) (he : 0 < ε) (hj : n ≤ j) :
    flux q (inner hq he n).w j = 0 ∧ energy q (inner hq he n).w j = 0 := by
  simp [flux,energy,inner_stop hq he hj,inner_stop hq he (by omega : n ≤ j+1)]

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

def linearFlux (q : ℝ) (n j : ℕ) :=
  q^j * ((1-q⁻¹)*ramp n j + q⁻¹ / n)

lemma inner_energy (hq : 1 < q) (he : 0 < ε) (n j : ℕ) :
    energy q (inner hq he n).w (j+1) = q^(j+1)*ramp n (j+1) := by
  have hp : 0 < q := by linarith
  simp only [energy,ks,inner]
  field_simp

lemma energy_le (hq : 1 < q) (he : 0 < ε) (n j : ℕ) :
    energy q (inner hq he n).w j ≤ q^j*ramp n j := by
  cases j with
  | zero => simp [energy,k0,ramp_nn]
  | succ j => exact (inner_energy hq he _ _).le

lemma inner_flux (hq : 1 < q) (he : 0 < ε) (hj : j < n) (hp : 0 < j) :
    flux q (inner hq he n).w j = linearFlux q n j := by
  have hp' : 0 < q := by linarith
  have hn : 0 < n := by omega
  simp only [flux,shellCoefficient,if_neg hp.ne',inner,linearFlux,ramp_step hj,pow_succ]
  field_simp
  ring

lemma flux_le (hq : 1 < q) (he : 0 < ε) (hj : j < n) :
    flux q (inner hq he n).w j ≤ linearFlux q n j := by
  by_cases hp : 0 < j
  · exact (inner_flux hq he hj hp).le
  have h := slope_pos hq
  have hr := ramp_nn n 0
  have hq' : 0 < q := by linarith
  rw [show j=0 by omega,flux,k0,zero_pow (by norm_num : 2 ≠ 0),zero_mul,linearFlux]
  positivity

lemma linear_flux_diff (hq : 1 < q) (hj : j < n) :
    linearFlux q n (j+1) - linearFlux q n j = alpha q * (q^(j+1)*ramp n (j+1)) := by
  have hp : 0 < q := by linarith
  have hn : 0 < n := by omega
  simp only [alpha,linearFlux,ramp_step hj,pow_succ]
  field_simp
  ring

lemma inner_gain (hq : 1 < q) (he : 0 < ε) (hj : j+1 < n) :
    alpha q * energy q (inner hq he n).w (j+1) ≤ gain q (inner hq he n).w (j+1) := by
  have h := Nat.lt_of_succ_lt hj
  rw [gain,Nat.add_sub_cancel,inner_energy,← linear_flux_diff hq h,inner_flux hq he hj (Nat.succ_pos j)]
  exact sub_le_sub le_rfl (flux_le hq he h)

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma energy_nn (q : ℝ) (a : Gauge) (j : ℕ) : 0 ≤ energy q a.w j :=
  mul_nonneg (sq_nonneg _) (a.nn _)

lemma energy_double (hq : 1 < q) (he : 0 < ε) (hj : j+1 < n) :
    energy q (inner hq he n).w j ≤ 2 * energy q (inner hq he n).w (j+1) := by
  have hp : 0 < q := by linarith
  rw [inner_energy,mul_left_comm]
  exact (energy_le hq he n j).trans (mul_le_mul (pow_le_pow_right₀ hq.le (Nat.le_succ _))
    (ramp_double hj) (ramp_nn ..) (by positivity))

lemma energy_last (hq : 1 < q) (he : 0 < ε) (j : ℕ) :
    energy q (inner hq he (j+1)).w j ≤ q^(j+1)/(j+1:ℕ) := by
  have hp : 0 < q := by linarith
  refine (energy_le hq he (j+1) j).trans ?_
  rw [ramp,Nat.add_sub_cancel_left,Nat.cast_one,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hq.le (Nat.le_succ _)) (by positivity)

def charge (q σ : ℝ) (w : Shell) (j : ℕ) :=
  pay q σ * (energy q w j + 2 * energy q w (j-1)) - σ^2 * gain q w j

lemma charge_neg (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (hj : j+1 < n) :
    charge q σ (inner hq he n).w (j+1) ≤ 0 := by
  have hd := mul_le_mul_of_nonneg_left (inner_gain hq he hj) (sq_nonneg σ)
  have hu := mul_le_mul_of_nonneg_left (energy_double hq he hj) (pay_pos hq hs).le
  have hv := mul_nonneg (pay_pos hq hs).le (energy_nn q (inner hq he n) (j+1))
  rw [charge,Nat.add_sub_cancel]
  unfold pay diss at *
  linarith only [hd,hu,hv]

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

def toll (q σ : ℝ) := 2 * pay q σ + σ^2

lemma toll_pos (hq : 1 < q) (hs : σ ≠ 0) : 0 < toll q σ := by
  have h := pay_pos hq hs
  unfold toll
  positivity

lemma charge_end (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (j : ℕ) :
    charge q σ (inner hq he (j+1)).w (j+1) ≤ toll q σ * (q^(j+1)/(j+1:ℕ)) := by
  obtain ⟨hf,hg⟩ := inner_zero hq he (le_refl (j+1))
  rw [charge,gain,Nat.add_sub_cancel,hg,hf]
  have heq : flux q (inner hq he (j+1)).w j = energy q (inner hq he (j+1)).w j := by
    rw [flux,energy,inner_stop hq he (le_refl (j+1)),sub_zero]
  rw [heq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (energy_last hq he j) (toll_pos hq hs).le)
  unfold toll
  ring

lemma charge_sum (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (hn : 0 < n) (hL : n ≤ L)
    (z : Shell) :
    (∑ i ∈ Finset.range L, charge q σ (inner hq he n).w (i+1) * z (i+1)^2) ≤
      toll q σ * (q^n/n) * z n^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let B := toll q σ * (q^(k+1)/(k+1:ℕ)) * z (k+1)^2
  have h (i : ℕ) (_ : i ∈ Finset.range L) :
      charge q σ (inner hq he (k+1)).w (i+1) * z (i+1)^2 ≤ if i=k then B else 0 := by
    split
    · subst i
      exact mul_le_mul_of_nonneg_right (charge_end hq hs he _) (sq_nonneg _)
    · rcases lt_or_gt_of_ne (by assumption : i ≠ k) with hl|hg
      · exact mul_nonpos_of_nonpos_of_nonneg (charge_neg hq hs he (by omega)) (sq_nonneg _)
      · obtain ⟨hu,hv⟩ := inner_zero hq he (show k+1 ≤ i from hg)
        obtain ⟨hw,hz⟩ := inner_zero hq he (show k+1 ≤ i+1 by omega)
        simp [charge,gain,hu,hv,hw,hz]
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hL)]

end

section

lemma bilinear {r w W : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (hu : w ≤ W)
    (k u v m : ℝ) :
    2*k*w*u*v*m ≤ r*(k^2*W)*v^2 + W*u^2*m^2/r := by
  have hh : 2*k*u*v*m ≤ r*k^2*v^2 + u^2*m^2/r := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hr]
    nlinarith [sq_nonneg (r*k*v-u*m)]
  have hn : 0 ≤ r*k^2*v^2 + u^2*m^2/r := by positivity
  calc
    _ = w*(2*k*u*v*m) := by ring
    _ ≤ W*(r*k^2*v^2 + u^2*m^2/r) :=
      (mul_le_mul_of_nonneg_left hh hw).trans (mul_le_mul_of_nonneg_right hu hn)
    _ = _ := by ring

lemma mixed {r w W : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (hu : w ≤ W)
    (k d z x y b : ℝ) :
    2*k*(w*z*(d*(x+y)) - W*d*(d*b+y*z)) ≤
      r*(k^2*W)*(d^2+2*z^2) + W*d^2*(3*(x^2+y^2)+b^2)/r := by
  have hW := hw.trans hu
  have hm := bilinear hr hw hu k d z (x+y)
  have hn := bilinear hr hW le_rfl k d z (-y)
  have hd := bilinear hr hW le_rfl k d d (-b)
  have hb : (x+y)^2 + (-y)^2 + (-b)^2 ≤ 3*(x^2+y^2)+b^2 := by
    nlinarith [sq_nonneg (x-y),sq_nonneg x]
  have hg := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (mul_nonneg hW (sq_nonneg d))) hr.le
  linear_combination hm + hn + hd + hg

def localMass (x y : Shell) (j : ℕ) := 3 * em x y j + x (j+1)^2

lemma local_nn (x y : Shell) (j : ℕ) : 0 ≤ localMass x y j :=
  add_nonneg (mul_nonneg (by norm_num) (em_nn ..)) (sq_nonneg _)

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma mass_step (x : Shell) (L : ℕ) : mass L x ≤ mass (L+1) x := by
  unfold mass
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma M_step (x y : Shell) (L : ℕ) : M L x y ≤ M (L+1) x y :=
  add_le_add (mass_step ..) (mass_step ..)

lemma local_sum (x y : Shell) (L : ℕ) :
    (∑ i ∈ Finset.range L, localMass x y (i+1)) ≤ 4 * M (L+1) x y := by
  have hu : (∑ i ∈ Finset.range L, x (i+2)^2) ≤ mass (L+1) x := by
    rw [mass,Finset.sum_range_succ']
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h := M_step x y L
  simp only [localMass,em,Finset.sum_add_distrib,← Finset.mul_sum]
  change 3 * M L x y + _ ≤ _
  have hb : mass (L+1) x ≤ M (L+1) x y := le_add_of_nonneg_right (mass_nn ..)
  linarith

lemma Gauge.coord (a : Gauge) (x : Shell) (hj : j < L) :
    a.w (j+1)*x (j+1)^2 ≤ a.S L x := by
  refine le_trans ?_ (le_add_of_nonneg_left a.pos.le)
  exact Finset.single_le_sum (f := fun i => a.w (i+1)*x (i+1)^2)
    (fun _ _ => mul_nonneg (a.nn _) (sq_nonneg _)) (Finset.mem_range.mpr hj)

def shiftCost (q σ : ℝ) (w z : Shell) (j : ℕ) :=
  pay q σ * energy q w j * (z j^2 + 2*z (j+1)^2)

def Udiff (x y : Shell) (i : ℕ) := (x i-y i)*(x i+y i)
def Vdiff (x y : Shell) (i : ℕ) := (x i-y i)*x (i+1)+y i*(x (i+1)-y (i+1))

lemma transport_le (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (n : ℕ) (hj : j < L)
    (x y : Shell) :
    let a := inner hq he n
    transport q a.w (x-y) (Udiff x y) (Vdiff x y) (j+1) ≤
      shiftCost q σ a.w (x-y) (j+1) + a.S L (x-y) * localMass x y (j+1) / pay q σ := by
  let a := inner hq he n
  have hp := pay_pos hq hs
  have h := mixed hp (a.nn (j+2)) (inner_mon hq he n (j+1)) (shellCoefficient q (j+1))
    ((x-y) (j+1)) ((x-y) (j+2)) (x (j+1)) (y (j+1)) (x (j+2))
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (a.coord (x-y) hj) (local_nn x y (j+1))) hp.le))

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma work_diff (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (n : ℕ) (hj : j < L)
    (x y : Shell) :
    let a := inner hq he n
    work q σ a.w (x-y) (Udiff x y) (Vdiff x y) (a.S L (x-y)) (j+1) ≤
      shiftCost q σ a.w (x-y) (j+1) / a.S L (x-y) + localMass x y (j+1) / pay q σ := by
  let a := inner hq he n
  have h := a.positive L (x-y)
  refine le_trans (sub_le_self _ (div_nonneg (sq_nonneg _) (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg _)))) ?_
  refine (div_le_div_of_nonneg_right (transport_le hq hs he n hj x y) h.le).trans_eq ?_
  rw [add_div,div_right_comm (a.S L (x-y) * _),mul_div_cancel_left₀ _ h.ne']

lemma shift_sum (q σ : ℝ) (w z : Shell) (hw : energy q w L = 0) :
    (∑ i ∈ Finset.range L, shiftCost q σ w z (i+1)) -
      σ^2 * (∑ i ∈ Finset.range L, gain q w (i+1)*z (i+1)^2) =
      ∑ i ∈ Finset.range L, charge q σ w (i+1)*z (i+1)^2 := by
  let f := fun j => 2*pay q σ*energy q w j*z (j+1)^2
  have h (i : ℕ) :
      shiftCost q σ w z (i+1) - σ^2 * (gain q w (i+1)*z (i+1)^2) =
        charge q σ w (i+1)*z (i+1)^2 + (f (i+1) - f i) := by
    simp only [shiftCost,charge,Nat.add_sub_cancel,f]
    ring
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [h,Finset.sum_add_distrib,Finset.sum_range_sub]
  have hL : f L = 0 := by simp [f,hw]
  have h0 : f 0 = 0 := by simp [f,energy,k0]
  rw [hL,h0,sub_zero,add_zero]

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma combine_diff (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (hn : 0 < n) (hL : n ≤ L)
    (x y : Shell) :
    let a := inner hq he n
    a.G L q σ (x-y) (drift q σ x - drift q σ y) ≤ 4 * M (L+1) x y / pay q σ +
      toll q σ * (q^n/n) * (x n - y n)^2 / a.S L (x-y) := by
  let a := inner hq he n
  let z := x-y
  have hS := a.positive L z
  have h0 : a.w (L+1) = 0 := inner_stop hq he (by omega)
  obtain ⟨hf,hg⟩ := inner_zero hq he hL
  have hd : drift q σ x - drift q σ y = driftUV q σ z (Udiff x y) (Vdiff x y) :=
    drift_difference ..
  have hu := Finset.sum_le_sum (s := Finset.range L) fun i hi =>
    work_diff hq hs he n (Finset.mem_range.mp hi) x y
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div] at hu
  dsimp only
  rw [hd,a.by_edges q σ z _ _ h0,hf,zero_mul]
  refine (add_le_add hu le_rfl).trans ?_
  have hx := div_le_div_of_nonneg_right (local_sum x y L) (pay_pos hq hs).le
  have hy := div_le_div_of_nonneg_right (charge_sum hq hs he hn hL z) hS.le
  rw [← shift_sum _ _ _ _ hg] at hy
  refine le_trans (le_of_eq ?_) (add_le_add hx hy)
  change _ + _ + σ^2 * (0 - _) / a.S L z = _
  unfold z a
  ring

def excess (q σ ε : ℝ) := 2 * toll q σ / ε

lemma inner_est (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (hn : 0 < n) (hL : n ≤ L)
    (x y : Shell) :
    (inner hq he n).G L q σ (x-y) (drift q σ x - drift q σ y) ≤
      4 / pay q σ * M (L+1) x y + excess q σ ε / n * q^n * em x y n := by
  have hp : 0 < q := by linarith
  have ht := toll_pos hq hs
  have hv : (x n-y n)^2 ≤ 2*em x y n := by unfold em; nlinarith [sq_nonneg (x n + y n)]
  refine (combine_diff hq hs he hn hL x y).trans (add_le_add (by exact le_of_eq (by ring)) ?_)
  calc
    _ ≤ toll q σ * (q^n/n) * (x n-y n)^2 / ε :=
      div_le_div_of_nonneg_left (by positivity) he ((inner hq he n).ge ..)
    _ ≤ toll q σ * (q^n/n) * (2*em x y n) / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) he.le
    _ = _ := by unfold excess; ring

end

/-! ## Combining the three blocks -/

section

variable {q σ ε R : ℝ} {n L j : ℕ}

def triple (hq : 1 < q) (he : 0 < ε) (hR : 0 < R) (n L : ℕ) :
    Test (Block L) (Fin 3) where
  a := ![(outer hq n L).lift L 0,(outer hq n L).lift L 1,(inner hq he n).lift L 2]
  R := R
  pos := hR

def logS (a : Gauge) (L : ℕ) (x : Shell) := Real.log (a.S L x / a.c)

lemma logS_nn (a : Gauge) (L : ℕ) (x : Shell) : 0 ≤ logS a L x :=
  Real.log_nonneg ((one_le_div a.pos).mpr (a.ge ..))

lemma log_outer (hq : 1 < q) (n L : ℕ) (x : Shell) :
    logS (outer hq n L) L x = Real.log ((outer hq n L).S L x) := by
  simp only [logS,show (outer hq n L).c = 1 from rfl,div_one]

lemma total_eq (hq : 1 < q) (he : 0 < ε) (hR : 0 < R) (n L : ℕ) (x y : Shell) :
    (triple hq he hR n L).total (blockX L x y) =
      logS (outer hq n L) L x + logS (outer hq n L) L y + logS (inner hq he n) L (x-y) := by
  rw [Test.total,Fin.sum_univ_three]
  change ((outer hq n L).lift L 0).val _ + ((outer hq n L).lift L 1).val _ +
    ((inner hq he n).lift L 2).val _ = _
  simp only [Weight.val,Gauge.den_eq]
  rfl

lemma total_controls (hq : 1 < q) (he : 0 < ε) (hR : 0 < R) (n L : ℕ) (x y : Shell)
    (h : (triple hq he hR n L).total (blockX L x y) < R + 1) :
    (outer hq n L).S L x ≤ Real.exp (R+1) ∧ (outer hq n L).S L y ≤ Real.exp (R+1) := by
  rw [total_eq] at h
  have ha := logS_nn (outer hq n L) L x
  have hb := logS_nn (outer hq n L) L y
  have hc := logS_nn (inner hq he n) L (x-y)
  constructor <;>
    rw [← Real.log_le_iff_le_exp ((outer hq n L).positive ..),← log_outer] <;> linarith

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma rate_sum (hq : 1 < q) (he : 0 < ε) (hR : 0 < R) (σ : ℝ) (hL : n ≤ L) (x y : Shell) :
    (∑ d, ((triple hq he hR n L).a d).rate (blockX L x y)
        (blockB L q σ x y).1 (blockB L q σ x y).2) =
      (outer hq n L).G L q σ x (drift q σ x) + (outer hq n L).G L q σ y (drift q σ y) +
      (inner hq he n).G L q σ (x-y) (drift q σ x - drift q σ y) := by
  rw [Fin.sum_univ_three]
  have h0 := (outer hq n L).rate_eq q σ x y (outer_end hq n L) 0
  have h1 := (outer hq n L).rate_eq q σ x y (outer_end hq n L) 1
  have h2 := (inner hq he n).rate_eq q σ x y (inner_stop hq he (by omega : n ≤ L+1)) 2
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2

def bulk (q σ : ℝ) := 4/σ^2 + 4/pay q σ
def outflow (q σ : ℝ) (n : ℕ) := σ^2 * q^n
def budget (q σ : ℝ) (n L : ℕ) (x y : Shell) :=
  bulk q σ * M (L+1) x y + outflow q σ n * em x y (L+1)

lemma bulk_nn (hq : 1 < q) (hs : σ ≠ 0) : 0 ≤ bulk q σ := by
  have h := pay_pos hq hs
  unfold bulk
  positivity

lemma outflow_pos (hq : 1 < q) (hs : σ ≠ 0) (n : ℕ) : 0 < outflow q σ n :=
  mul_pos (sq_pos_of_ne_zero hs) (pow_pos (by linarith) _)

lemma budget_nn (hq : 1 < q) (hs : σ ≠ 0) (n L : ℕ) (x y : Shell) :
    0 ≤ budget q σ n L x y :=
  add_nonneg (mul_nonneg (bulk_nn hq hs) (M_nn ..))
    (mul_nonneg (outflow_pos hq hs n).le (em_nn ..))

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

/-- The cutoff n is chosen after both the truncation level and the
regularization. This absorbs the last-shell term for the difference. -/
lemma test_cost (hq : 1 < q) (hs : σ ≠ 0) (he : 0 < ε) (hR : 0 < R) (hn : 0 < n)
    (hL : n ≤ L) (hpay : excess q σ ε / (n:ℝ) ≤ diss q σ / Real.exp (R+1)) (x y : Shell) :
    (triple hq he hR n L).cost (blockX L x y) (blockB L q σ x y).1
      (blockB L q σ x y).2 ≤ budget q σ n L x y := by
  apply Test.cost_le _ _ _ _ (budget_nn hq hs ..)
  intro h
  obtain ⟨hx,hy⟩ := total_controls hq he hR n L x y h
  rw [rate_sum hq he hR σ hL]
  refine (add_le_add (add_le_add (outer_est hq hs hn hL x hx) (outer_est hq hs hn hL y hy))
    (inner_est hq hs he hn hL x y)).trans ?_
  have hp : 0 < q := by linarith
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay
    (pow_pos hp n).le) (em_nn x y n)
  have hv := mul_le_mul_of_nonneg_left (M_step x y L) (show 0 ≤ 4/σ^2 by positivity)
  unfold budget bulk outflow
  unfold M em at *
  linear_combination hu + hv

lemma choose_inner (hq : 1 < q) (hs : σ ≠ 0) (ε R : ℝ) (i : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 2*i ≤ n ∧ excess q σ ε / n ≤ diss q σ / Real.exp (R+1) := by
  have ht : Tendsto (fun n : ℕ => excess q σ ε / (n:ℝ)) atTop (𝓝 0) :=
    dt_tendsto _
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop (2*i)).and
    (ht.eventually_le_const (div_pos (diss_pos hq hs) (Real.exp_pos _))))).exists

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma mass_initial {u : Shell} (hu : Summable (fun i => u i ^ 2)) (L : ℕ) :
    mass L u ≤ ∑' i, u i^2 := by
  have h := hu.sum_le_tsum (Finset.range (L+1)) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_range_succ'] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

lemma logS_initial (hq : 1 < q) (n L : ℕ) (u : Shell) :
    logS (outer hq n L) L u ≤ mass L u := by
  rw [log_outer]
  refine (Real.log_le_sub_one_of_pos ((outer hq n L).positive L u)).trans ?_
  rw [Gauge.S,show (outer hq n L).c = 1 from rfl, add_sub_cancel_left]
  refine Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (sq_nonneg _) ?_
  have h : i+1 ≤ L := Finset.mem_range.mp hi
  simp only [outer,if_pos h]
  exact tail_le hq ..

lemma value_initial (hq : 1 < q) (he : 0 < ε) (hR : 0 < R) (n L : ℕ) {u : Shell}
    (hu : Summable (fun i => u i ^ 2)) :
    (triple hq he hR n L).value (blockX L u u) ≤ 2*∑' i, u i^2 := by
  refine (min_le_right ..).trans ?_
  have h : logS (inner hq he n) L (u-u) = 0 := by
    simp [logS,Gauge.S,inner,he.ne']
  rw [total_eq,h]
  linarith [(logS_initial hq n L u).trans (mass_initial hu L)]

lemma ramp_half (hn : 0 < n) (hj : 2*j ≤ n) : 1/2 ≤ ramp n j := by
  unfold ramp
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show n ≤ (n-j)*2 by omega)

end

section

variable {q σ ε R : ℝ} {n L j : ℕ}

lemma value_full (hq : 1 < q) (he : 0 < ε) (hR : 0 < R)
    (hj : 0 < j) (hj' : 2*j ≤ n) (hL : n ≤ L) (x y : Shell)
    (hd : ε * Real.exp R * (2*q^j) ≤ (x j-y j)^2) :
    (triple hq he hR n L).value (blockX L x y) = R := by
  have hn : 0 < n := by omega
  have hp : 0 < q := by linarith
  have hcoord : (inner hq he n).w j * (x j-y j)^2 ≤ (inner hq he n).S L (x-y) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (inner hq he n).coord (x-y) (by omega : i < L)
  have hlo : ε * Real.exp R ≤ (inner hq he n).S L (x-y) := by
    refine le_trans ?_ hcoord
    calc
      _ = (1/2/q^j)*(ε*Real.exp R*(2*q^j)) := by field_simp
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (ramp_half hn hj') (by positivity)) hd
        (by positivity) ((inner hq he n).nn _)
  have hlog : R ≤ logS (inner hq he n) L (x-y) := by
    rw [logS, show (inner hq he n).c = ε from rfl, ← Real.exp_le_exp,Real.exp_log
      (div_pos ((inner hq he n).positive ..) he),le_div_iff₀ he,mul_comm]
    exact hlo
  apply min_eq_left
  rw [total_eq]
  exact hlog.trans (le_add_of_nonneg_left (add_nonneg (logS_nn ..) (logS_nn ..)))

end

/-! ## Summability of the boundary costs -/

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

/- The moment hypothesis pays for the sum of the expected space-time
energies. The harmonic tail lets us take L large *after* fixing n. -/
lemma exp_dom (x y : ℝ≥0∞) : x ≤ extendedExp x * (1+y)^2 := by
  have hx : x ≤ extendedExp x := by
    by_cases h : x = ⊤
    · simp [extendedExp,h]
    rw [extendedExp,if_neg h]
    exact (le_of_eq (ENNReal.ofReal_toReal h).symm).trans (ENNReal.ofReal_le_ofReal
      (by linarith [Real.add_one_le_exp x.toReal]))
  exact hx.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))

def line (a : ShellProcess Ω) (t : ℝ) (i : ℕ) (ω : Ω) :=
  ∫⁻ r in Ioc 0 t, ENNReal.ofReal (a i r ω ^ 2)
def fee (P : Measure Ω) (a : ShellProcess Ω) (t : ℝ) (i : ℕ) := ∫⁻ ω, line a t i ω ∂P
def fuel (a : ShellProcess Ω) (t : ℝ) (i : ℕ) (ω : Ω) := ∫ r in 0..t, a i r ω ^ 2

lemma line_m (ha : IsSolution P F T q σ W u a) (t : ℝ) (i : ℕ) :
    Measurable (line a t i) :=
  (((ha.1 i).pow_const 2).ennreal_ofReal).lintegral_prod_left'

lemma fee_total (ha : IsSolution P F T q σ W u a) (t : ℝ) :
    (∑' i, fee P a t i) = ∫⁻ ω, (∫⁻ r in Ioc 0 t, ∑' i, ENNReal.ofReal (a i r ω ^ 2)) ∂P := by
  rw [show (∑' i, fee P a t i) = ∫⁻ ω, ∑' i, line a t i ω ∂P from
    (lintegral_tsum (fun i => (line_m ha t i).aemeasurable)).symm]
  refine lintegral_congr fun ω => ?_
  symm
  exact lintegral_tsum fun i => (((ha.1 i).comp
    (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal.aemeasurable

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma fee_finite (hs : σ ≠ 0) (ha : IsSolution P F T q σ W u a) (ht : t ≤ T) :
    (∑' i, fee P a t i) ≠ ⊤ := by
  let c := ENNReal.ofReal (1/σ^2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1/σ^2)).ne'
  have h : c * ∑' i, fee P a t i < ⊤ := by
    rw [fee_total ha,← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (ha.2.2.2.2 0)
    refine le_trans ?_ (exp_dom _ _)
    exact mul_le_mul_right (lintegral_mono_set
      (show Ioc 0 t ⊆ Icc 0 T from fun _ h => ⟨h.1.le,h.2.trans ht⟩)) _
  exact fun h' => h.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨hc,h'⟩))

lemma fuel_eq (ha : IsSolution P F T q σ W u a) (ht : 0 ≤ t) (i : ℕ) (ω : Ω) :
    fuel a t i ω = (line a t i ω).toReal := by
  rw [fuel, intervalIntegral.integral_of_le ht]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (((ha.1 i).comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable

lemma fuel_int (hs : σ ≠ 0) (ha : IsSolution P F T q σ W u a) (ht : t ∈ Icc 0 T)
    (i : ℕ) : Integrable (fuel a t i) P ∧ (∫ ω, fuel a t i ω ∂P) = (fee P a t i).toReal := by
  have hh := ENNReal.ne_top_of_tsum_ne_top (fee_finite hs ha ht.2) i
  have hm := (line_m ha t i).aemeasurable (μ := P)
  have hf := ae_lt_top' hm hh
  rw [show fuel a t i = fun ω => (line a t i ω).toReal from funext (fuel_eq ha ht.1 i)]
  exact ⟨(integrable_toReal_iff hm (hf.mono fun _ h => h.ne)).mpr hh,integral_toReal hm hf⟩

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

def fees (P : Measure Ω) (a b : ShellProcess Ω) (t : ℝ) (i : ℕ) :=
  (fee P a t i).toReal + (fee P b t i).toReal

lemma fees_nn (P : Measure Ω) (a b : ShellProcess Ω) (t : ℝ) (i : ℕ) :
    0 ≤ fees P a b t i := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma fees_sum (hs : σ ≠ 0) (ha : IsSolution P F T q σ W u a)
    (hb : IsSolution P F T q σ W u b) (ht : t ≤ T) : Summable (fees P a b t) :=
  (ENNReal.summable_toReal (fee_finite hs ha ht)).add (ENNReal.summable_toReal (fee_finite hs hb ht))

lemma choose_outer {f : ℕ → ℝ} (hf : Summable f) (q σ : ℝ) (n : ℕ) :
    ∃ L : ℕ, n ≤ L ∧ outflow q σ n * f (L+1) ≤ 1 := by
  have h := (hf.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul (outflow q σ n)
  rw [mul_zero] at h
  exact ((eventually_ge_atTop n).and (h.eventually_le_const zero_lt_one)).exists

def pairFuel (a b : ShellProcess Ω) (t : ℝ) (i : ℕ) (ω : Ω) :=
  fuel a t i ω + fuel b t i ω

lemma pair_int (hs : σ ≠ 0) (ha : IsSolution P F T q σ W u a)
    (hb : IsSolution P F T q σ W u b) (ht : t ∈ Icc 0 T) (i : ℕ) :
    Integrable (pairFuel a b t i) P ∧ (∫ ω, pairFuel a b t i ω ∂P) = fees P a b t i := by
  obtain ⟨hx,hx'⟩ := fuel_int hs ha ht i
  obtain ⟨hy,hy'⟩ := fuel_int hs hb ht i
  exact ⟨hx.add hy,(integral_add hx hy).trans (congrArg₂ (· + ·) hx' hy')⟩

lemma pair_sum_eq (x y : Shell) (L : ℕ) :
    M L x y = ∑ i ∈ Finset.range L, em x y (i+1) := by
  simp only [M,mass,em,Finset.sum_add_distrib]

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

def majorant (q σ : ℝ) (n L : ℕ) (a b : ShellProcess Ω) (s : ℝ) (ω : Ω) :=
  budget q σ n L (point a s ω) (point b s ω)

def integrated (q σ : ℝ) (n L : ℕ) (a b : ShellProcess Ω) (t : ℝ) (ω : Ω) :=
  bulk q σ * (∑ i ∈ Finset.range (L+1), pairFuel a b t (i+1) ω) +
    outflow q σ n * pairFuel a b t (L+1) ω

lemma majorant_path (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b)
    (ht : t ∈ Icc 0 T) (n L : ℕ) :
    ∀ᵐ ω ∂P, ContinuousOn (fun s => majorant q σ n L a b s ω) (Icc 0 t) ∧
      (∫ s in 0..t, majorant q σ n L a b s ω) = integrated q σ n L a b t ω := by
  filter_upwards [ha.2.2.1,hb.2.2.1] with ω hx hy
  let f := fun (i : ℕ) s => a i s ω ^ 2 + b i s ω ^ 2
  have hc (i : ℕ) : ContinuousOn (f i) (Icc 0 t) :=
    (((hx.1 i).pow 2).add ((hy.1 i).pow 2)).mono (Icc_subset_Icc le_rfl ht.2)
  have hi (i : ℕ) : IntervalIntegrable (f i) volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hc _)
  have he (i : ℕ) : (∫ s in 0..t, f i s) = pairFuel a b t i ω := by
    refine intervalIntegral.integral_add ?_ ?_
    · exact ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact ((hx.1 i).pow 2).mono (Icc_subset_Icc le_rfl ht.2))
    · exact ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact ((hy.1 i).pow 2).mono (Icc_subset_Icc le_rfl ht.2))
  simp only [majorant, budget,pair_sum_eq]
  have hu : ContinuousOn (fun s => ∑ i ∈ Finset.range (L+1), f (i+1) s) (Icc 0 t) :=
    continuousOn_finsetSum _ fun _ _ => hc _
  refine ⟨(continuousOn_const.mul hu).add (continuousOn_const.mul (hc _)), ?_⟩
  have hI := ContinuousOn.intervalIntegrable (μ := volume) (a := 0) (b := t)
    (by rw [uIcc_of_le ht.1]; exact hu)
  erw [intervalIntegral.integral_add (hI.const_mul _) ((hi (L+1)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hi (i+1))]
  simp only [he,integrated]

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma majorant_int (hq : 1 < q) (hs : σ ≠ 0) (ha : IsSolution P F T q σ W u a)
    (hb : IsSolution P F T q σ W u b) (ht : t ∈ Icc 0 T) (n L : ℕ)
    (hl : outflow q σ n * fees P a b t (L+1) ≤ 1) :
    Integrable (fun ω => ∫ s in 0..t, majorant q σ n L a b s ω) P ∧
      (∫ ω, (∫ s in 0..t, majorant q σ n L a b s ω) ∂P) ≤
        bulk q σ * (∑' i, fees P a b t i) + 1 := by
  have hi := pair_int hs ha hb ht
  have hm := integrable_finsetSum (Finset.range (L+1)) fun i _ => (hi (i+1)).1
  have he : (fun ω => ∫ s in 0..t, majorant q σ n L a b s ω) =ᵐ[P]
      integrated q σ n L a b t := (majorant_path ha hb ht n L).mono fun _ h => h.2
  refine ⟨((hm.const_mul _).add ((hi (L+1)).1.const_mul _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  unfold integrated
  rw [integral_add (hm.const_mul _) ((hi (L+1)).1.const_mul _),integral_const_mul,
    integral_const_mul,integral_finsetSum _ fun i _ => (hi (i+1)).1]
  simp only [fun i => (hi i).2]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (bulk_nn hq hs)) hl
  have hu := (fees_sum hs ha hb ht.2).sum_le_tsum (Finset.range (L+1+1))
    (fun i _ => fees_nn ..)
  rw [Finset.sum_range_succ'] at hu
  exact (le_add_of_nonneg_right (fees_nn ..)).trans hu

end

/-! ## The uniform expectation bound and indistinguishability -/

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma mean_initial (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0)
    (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b) (hT : 0 ≤ T)
    (hu' : Summable (fun i => u i^2)) (hq : 1 < q) {ε R : ℝ}
    (he : 0 < ε) (hR : 0 < R) (n L : ℕ) :
    (∫ ω, (triple hq he hR n L).value (sample L a b 0 ω) ∂P) ≤ 2*∑' i, u i^2 := by
  have hm : Measurable (sample L a b 0) :=
    ((projected L hW hu ha hb).X_meas ⟨le_rfl,hT⟩)
  have hi := (triple hq he hR n L).int_value (P := P) _ hm
  have hl : ∀ᵐ ω ∂P, (triple hq he hR n L).value (sample L a b 0 ω) ≤ 2*∑' i, u i^2 := by
    filter_upwards [from_initial ha hT hu,from_initial hb hT hu] with ω hx hy
    rw [sample,hx,hy]
    exact value_initial hq he hR n L hu'
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hi (integrable_const _) hl

def allowance (P : Measure Ω) (u : Shell) (a b : ShellProcess Ω) (q σ t : ℝ) :=
  2*(∑' i, u i^2) + (bulk q σ * (∑' i, fees P a b t i) + 1)

lemma mean_control (hq : 1 < q) (hs : σ ≠ 0)
    (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0) (hu' : Summable (fun i => u i^2))
    (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b)
    (ht : t ∈ Ioc 0 T)
    {ε R : ℝ} (he : 0 < ε) (hR : 0 < R) {n L : ℕ} (hn : 0 < n)
    (hL : n ≤ L) (hpay : excess q σ ε / (n:ℝ) ≤ diss q σ / Real.exp (R+1))
    (hl : outflow q σ n * fees P a b t (L+1) ≤ 1) :
    (∫ ω, (triple hq he hR n L).value (sample L a b t ω) ∂P) ≤ allowance P u a b q σ t := by
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  obtain ⟨hi,hb'⟩ := majorant_int hq hs ha hb ht' n L hl
  have hc := (majorant_path ha hb ht' n L).mono fun _ h => h.1
  have h := (projected L hW hu ha hb).test_bound (triple hq he hR n L) ht hc hi
    (Eventually.of_forall fun ω s _ =>
      test_cost hq hs he hR hn hL hpay (point a s ω) (point b s ω))
  exact h.trans (add_le_add
    (mean_initial hW hu ha hb (ht.1.le.trans ht.2) hu' hq he hR n L) hb')

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma small_gap (hq : 1 < q) (hs : σ ≠ 0)
    (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0) (hu' : Summable (fun i => u i^2))
    (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b)
    (ht : t ∈ Ioc 0 T)
    {j : ℕ} (hj : 0 < j) {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ ω ∂P, (a j t ω - b j t ω)^2 < δ := by
  let E := {ω | δ ≤ (a j t ω - b j t ω)^2}
  have hE : MeasurableSet E := by
    have ha' := (ha.2.1 j t ⟨ht.1.le,ht.2⟩).mono (F.le _) le_rfl
    have hb' := (hb.2.1 j t ⟨ht.1.le,ht.2⟩).mono (F.le _) le_rfl
    exact measurableSet_le measurable_const ((ha'.sub hb').pow_const 2)
  rw [ae_iff]
  simp only [not_lt]
  change P E = 0
  apply (measureReal_eq_zero_iff (measure_ne_top P E)).mp
  by_contra hne
  have hp : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  let C := allowance P u a b q σ t
  let R := max 1 ((C+1)/P.real E)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  have hbnd : C+1 ≤ P.real E * R := by
    rw [mul_comm,← div_le_iff₀ hp]
    exact le_max_right ..
  let ε := δ / (Real.exp R * (2*q^j))
  have hqp : 0 < q := by linarith
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn,hjn,hpay⟩ := choose_inner hq hs ε R j
  obtain ⟨L,hL,hl⟩ := choose_outer (fees_sum hs ha hb ht.2) q σ n
  let p := triple hq he hR n L
  have hv := mean_control hq hs hW hu hu' ha hb ht he hR hn hL hpay hl
  have hm : Measurable (sample L a b t) :=
    (projected L hW hu ha hb).X_meas ⟨ht.1.le,ht.2⟩
  have hlb : (∫ ω, E.indicator (fun _ => R) ω ∂P) ≤ C := by
    refine (integral_mono ((integrable_const R).indicator hE) (p.int_value _ hm) ?_).trans hv
    intro ω
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h]
      apply le_of_eq
      symm
      exact value_full hq he hR hj hjn hL (point a t ω) (point b t ω) (by
        unfold ε
        rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
        exact h)
    · rw [Set.indicator_of_notMem h]
      exact p.value_nn _
  rw [integral_indicator_const _ hE,smul_eq_mul] at hlb
  exact (lt_add_one C).not_ge (hbnd.trans hlb)

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ} {T q σ : ℝ} {W a b : ShellProcess Ω} {u : Shell}
variable {L : ℕ} {t : ℝ}

lemma fixed_time (hq : 1 < q) (hs : σ ≠ 0)
    (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0) (hu' : Summable (fun i => u i^2))
    (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b)
    (ht : t ∈ Icc 0 T) (j : ℕ) :
    ∀ᵐ ω ∂P, a j t ω = b j t ω := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    filter_upwards [from_initial ha ht.2 hu, from_initial hb ht.2 hu] with ω hx hy
    exact congrFun (hx.trans hy.symm) j
  rcases Nat.eq_zero_or_pos j with hj|hj
  · subst j
    filter_upwards [ha.2.2.1,hb.2.2.1] with ω hx hy
    exact (hx.2 t ht).1.trans (hy.2 t ht).1.symm
  have hall := ae_all_iff.mpr fun k : ℕ => small_gap hq hs hW hu hu' ha hb
    (show t ∈ Ioc 0 T from ⟨h,ht.2⟩) hj (by positivity : 0 < 1/((k:ℝ)+1))
  filter_upwards [hall] with ω hω
  by_contra hne
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hpos
  exact hk.not_ge (hω k).le

lemma indistinguishable (hq : 1 < q) (hs : σ ≠ 0)
    (hW : AreBrownianDrivers P F T W) (hu : u 0 = 0) (hu' : Summable (fun i => u i^2))
    (ha : IsSolution P F T q σ W u a) (hb : IsSolution P F T q σ W u b) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t ∈ Icc 0 T, a n t ω = b n t ω := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Icc 0 T)
  apply ae_all_iff.mpr
  intro n
  have h : ∀ᵐ ω ∂P, ∀ r ∈ D, a n (r:ℝ) ω = b n (r:ℝ) ω :=
    (ae_ball_iff hD).mpr fun r _ => fixed_time hq hs hW hu hu' ha hb r.property n
  filter_upwards [ha.2.2.1,hb.2.2.1,h] with ω hx hy he t ht
  have heq := Continuous.ext_on hd (continuousOn_iff_continuous_restrict.mp (hx.1 n))
    (continuousOn_iff_continuous_restrict.mp (hy.1 n)) (fun _ hr => he _ hr)
  exact congrFun heq ⟨t,ht⟩

end

end
end Cascade

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_10203.main := by
  intro T q σ _hT hq hs Ω mΩ P hP F _hF _hr W hW u hu hsum a b ha hb
  exact Cascade.indistinguishable hq hs hW hu hsum ha hb
