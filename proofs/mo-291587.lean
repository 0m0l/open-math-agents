import OMAStatements.S_mo_291587
import Mathlib

-- Credit: @Cameron-Lyons (Codex, gpt-6.3-astra)
/-!
# An unbalanced split with a strictly smaller zero

Changwei Xiong's question https://mathoverflow.net/questions/291587,
formalized by @samuelmichelich. Alexandru Kristály, Fundamental tones of
clamped plates in nonpositively curved spaces, arXiv:1909.02350, §5.2,
reports numerical failure of a related comparison in dimension two and
proves asymptotic failure in dimension three. Thanks to @bUbUsHeD for
locating this work and to @SirMacke for the log-derivative observation.

Here L = -16/7. We exclude every admissible endpoint zero with c² ≤ 2,
then set c² = 2 and apply the intermediate value theorem to a continuous
expression in the split parameter. At the zero all four denominators are
nonzero. In particular we do not count a limiting pole at the equal split.
This disproves the stated comparison and does not address the underlying
geometric eigenvalue conjecture.

Write t for the nonnegative magnitude of a negative argument, x=t/(1+t),
and z=p(1-p). Up to a common factor the two Pfaff series are real series
F and M satisfying (1-x)F'=-zM and x(1-x)M'=F-M. We prove this formally
using the product rule in the ring of power series. The summability and
error estimates, interval enclosures and sign checks are all proved below.
-/

noncomputable section
namespace SplitGauss
open PowerSeries Filter Finset OMA.S_mo_291587
open scoped Topology

def G (a b c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (ordinaryHypergeometricCoefficient a b c)

def H (p : ℂ) := G p p 1
def N (p : ℂ) := G (p+1) p 2
def E (p : ℂ) := G (-p) 1 1

lemma firstG (a b c : ℂ) : coeff 0 (G a b c) = 1 := by
  simp [G, ordinaryHypergeometricCoefficient]

lemma stepG (a b c : ℂ) (hc : 0 < c.re) (n : ℕ) :
    ((n:ℂ)+1)*(c+n)*coeff (n+1) (G a b c) =
      (a+n)*(b+n)*coeff n (G a b c) := by
  have hn : (n:ℂ)+1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hcn : c + (n:ℂ) ≠ 0 := by
    intro ez
    have l := congrArg Complex.re ez
    simp at l
    have n0 : (0:ℝ) ≤ n := by positivity
    linarith
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hP : (ascPochhammer ℂ n).eval c ≠ 0 := by
    rw [Ne,ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j,_,e⟩
    have l := congrArg Complex.re e
    simp at l
    have j0 : (0:ℝ) ≤ j := by positivity
    linarith
  simp only [G, coeff_mk, ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, ascPochhammer_succ_eval]
  field_simp

lemma hstep (p : ℂ) (n : ℕ) :
    ((n:ℂ)+1)^2 * coeff (n+1) (H p) = (p+n)^2 * coeff n (H p) := by
  simpa only [H, sq, add_comm (1:ℂ)] using stepG p p 1 (by norm_num) n

lemma nstep (p : ℂ) (n : ℕ) :
    ((n:ℂ)+1)*((n:ℂ)+2)*coeff (n+1) (N p) =
      (p+(n:ℂ)+1)*(p+n)*coeff n (N p) := by
  unfold N
  linear_combination stepG (p+1) p 2 (by norm_num) n

lemma contig (p : ℂ) (n : ℕ) :
    p*((n:ℂ)+1)*coeff n (N p) = (p+n)*coeff n (H p) := by
  induction n with
  | zero => simp [N,H,firstG]
  | succ n ih =>
    push_cast
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination
      p*((n:ℂ)+1) * nstep p n - (p+(n:ℂ)+1) * hstep p n +
      (p+(n:ℂ)+1)*(p+n) * ih

lemma hrow (p : ℂ) (n : ℕ) :
    ((n:ℂ)+1)*coeff (n+1) (H p) =
      ((n:ℂ)+p)*coeff n (H p) - p*(1-p)*coeff n (N p) := by
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ hn
  linear_combination hstep p n + (1-p)*contig p n

lemma nrow (p : ℂ) (n : ℕ) :
    ((n:ℂ)+2)*coeff (n+1) (N p) =
      coeff (n+1) (H p) + (p+n)*coeff n (N p) := by
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination ((n:ℂ)+1)*nstep p n - hstep p n + (p+n)*contig p n

lemma shift (S : PowerSeries ℂ) (n : ℕ) :
    coeff (n+1) (X*S) = coeff n S := by
  simp

lemma euler (S : PowerSeries ℂ) (n : ℕ) :
    coeff n (X * derivative ℂ S) = (n:ℂ) * coeff n S := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => rw [shift,coeff_derivative]; push_cast; ring

lemma diff (S : PowerSeries ℂ) (n : ℕ) :
    coeff n ((1-X) * derivative ℂ S) =
      ((n:ℂ)+1) * coeff (n+1) S - n * coeff n S := by
  rw [sub_mul, one_mul, map_sub, euler, coeff_derivative, mul_comm]

lemma derE (p : ℂ) :
    (1-X) * derivative ℂ (E p) = -(C p * E p) := by
  ext n
  rw [diff,map_neg,coeff_C_mul]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold E
  apply mul_left_cancel₀ hn
  linear_combination stepG (-p) 1 1 (by norm_num) n

lemma derH (p : ℂ) :
    (1-X) * derivative ℂ (H p) = C p * H p - C (p*(1-p)) * N p := by
  ext n
  rw [diff, map_sub, coeff_C_mul, coeff_C_mul]
  linear_combination hrow p n

lemma derN (p : ℂ) :
    X * ((1-X) * derivative ℂ (N p)) = H p - N p + C p * (X * N p) := by
  ext n
  cases n with
  | zero =>
    have f (a b c : ℂ) : constantCoeff (G a b c) = 1 := by
      simpa only [coeff_zero_eq_constantCoeff] using firstG a b c
    simp [coeff_zero_eq_constantCoeff, H,N,f]
  | succ n =>
    rw [shift,diff,map_add,map_sub,coeff_C_mul,shift]
    linear_combination nrow p n

lemma productH (p : ℂ) :
    (1-X) * derivative ℂ (E p * H p) = -(C (p*(1-p)) * (E p * N p)) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  calc
    _ = E p * ((1-X) * derivative ℂ (H p)) + H p * ((1-X) * derivative ℂ (E p)) := by ring
    _ = _ := by rw [derH, derE]; ring

lemma productN (p : ℂ) :
    X * ((1-X) * derivative ℂ (E p * N p)) = E p * H p - E p * N p := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  calc
    _ = E p * (X * ((1-X) * derivative ℂ (N p))) +
        X * N p * ((1-X) * derivative ℂ (E p)) := by ring
    _ = _ := by rw [derN,derE]; ring

/-- Coefficients of the real system, in the variable x = t/(1+t). -/
def rows (z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | n+1 =>
    let r := rows z n
    let f := (n*r.1 - z*r.2) / ((n:ℝ)+1)
    (f, (f + n*r.2) / ((n:ℝ)+2))

def cf (z : ℝ) (n : ℕ) := (rows z n).1
def cm (z : ℝ) (n : ℕ) := (rows z n).2

lemma cf_succ (z : ℝ) (n : ℕ) : cf z (n+1) =
    (n * cf z n - z * cm z n) / ((n:ℝ)+1) := rfl

lemma cm_succ (z : ℝ) (n : ℕ) : cm z (n+1) =
    (cf z (n+1) + n * cm z n) / ((n:ℝ)+2) := rfl

lemma formal (p : ℂ) (z : ℝ) (h : p*(1-p) = z) (n : ℕ) :
    coeff n (E p * H p) = (cf z n : ℂ) ∧ coeff n (E p * N p) = (cm z n : ℂ) := by
  induction n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff,E,H,N,G,cf,cm,rows,ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have e₁ := congrArg (coeff n) (productH p)
    have e₂ := congrArg (coeff (n+1)) (productN p)
    rw [diff,map_neg,coeff_C_mul,h,ih.1,ih.2] at e₁
    rw [shift,diff,map_sub,ih.2] at e₂
    have hp : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hq : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
    have hf : coeff (n+1) (E p * H p) = (cf z (n+1):ℂ) := by
      rw [cf_succ]
      push_cast
      apply (eq_div_iff hp).mpr
      linear_combination e₁
    refine ⟨hf,?_⟩
    rw [hf] at e₂
    rw [cm_succ]
    push_cast
    apply (eq_div_iff hq).mpr
    linear_combination e₂

def ev (S : PowerSeries ℂ) (x : ℂ) : ℂ := ∑' n : ℕ, coeff n S * x^n

lemma evG (a b c x : ℂ) : ev (G a b c) x = ordinaryHypergeometric a b c x := by
  rw [ev, ordinaryHypergeometric_eq_tsum]
  simp only [G,coeff_mk,ordinaryHypergeometricCoefficient,smul_eq_mul]

lemma convG (a b c x : ℂ) (hx : ‖x‖ < 1) :
    Summable (fun n => ‖coeff n (G a b c) * x^n‖) := by
  have rad : 1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
    by_cases ok : ∀ k : ℕ, (k:ℂ) ≠ -a ∧ (k:ℂ) ≠ -b ∧ (k:ℂ) ≠ -c
    · rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c ok]
    push Not at ok
    obtain ⟨k,h⟩ := ok
    by_cases ha : (k:ℂ) = -a
    · rw [show a = -(k:ℂ) by rw [ha,neg_neg], ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    by_cases hb : (k:ℂ) = -b
    · rw [show b = -(k:ℂ) by rw [hb,neg_neg], ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    rw [show c = -(k:ℂ) by rw [h ha hb,neg_neg], ordinaryHypergeometric_radius_top_of_neg_nat₃]
    exact le_top
  have hm : x ∈ Metric.eball (0:ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    refine lt_of_lt_of_le ?_ rad
    simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x)).mpr hx
  have ha := (ordinaryHypergeometricSeries ℂ a b c).summable_norm_apply hm
  simpa only [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    G, coeff_mk, smul_eq_mul] using ha

lemma evaluate_mul (a b c d e f x : ℂ) (hx : ‖x‖ < 1) :
    ev (G a b c * G d e f) x = ev (G a b c) x * ev (G d e f) x := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (convG a b c x hx) (convG d e f x hx)]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  have eq : ij.1+ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← eq,pow_add]
  ring

def F (z x : ℝ) := ∑' n : ℕ, cf z n * x^n
def M (z x : ℝ) := ∑' n : ℕ, cm z n * x^n

lemma evaluate (p : ℂ) (z x : ℝ) (h : p*(1-p) = z) (hx : ‖(x:ℂ)‖ < 1) :
    (F z x : ℂ) = ev (E p) x * ev (H p) x ∧
    (M z x : ℂ) = ev (E p) x * ev (N p) x := by
  have u : ev (E p * H p) x = ev (E p) x * ev (H p) x :=
    evaluate_mul _ _ _ _ _ _ _ hx
  have v : ev (E p * N p) x = ev (E p) x * ev (N p) x :=
    evaluate_mul _ _ _ _ _ _ _ hx
  rw [←u, ←v, F,M,Complex.ofReal_tsum,Complex.ofReal_tsum]
  constructor
  · refine tsum_congr fun n => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, (formal p z h n).1]
  · refine tsum_congr fun n => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, (formal p z h n).2]

lemma root_id (z : ℝ) :
    quadraticRoot z * (1-quadraticRoot z) = (z:ℂ) := by
  unfold quadraticRoot
  dsimp only
  split
  · rename_i h
    have e := congrArg Complex.ofReal (Real.sq_sqrt h)
    push_cast at e
    linear_combination -e/4
  · rename_i h
    have e := congrArg Complex.ofReal (Real.sq_sqrt (by linarith : 0 ≤ -(1-4*z)))
    push_cast at e
    linear_combination -((Real.sqrt (-(1-4*z)) : ℂ)^2 / 4) * Complex.I_sq + e/4

def arg (t : ℝ) : ℝ := t / (1+t)

lemma arg_norm {t : ℝ} (ht : 0 ≤ t) : ‖(arg t:ℂ)‖ < 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold arg
  rw [abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith

lemma denom (p : ℂ) (t : ℝ) : denominator p (-t) =
    Complex.exp (-p * (Real.log (1+t):ℂ)) * ev (H p) (arg t) := by
  unfold denominator hypergeometric H arg
  rw [evG, show 1-(1-p) = p by ring, show -t/(-t-1) = t/(1+t) by
    rw [show -t-1 = -(1+t) by ring, neg_div_neg_eq],sub_neg_eq_add]

lemma numer (p : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (1+(t:ℂ)) * hypergeometric (1+p) (2-p) 2 (-t) =
      Complex.exp (-p * (Real.log (1+t):ℂ)) * ev (N p) (arg t) := by
  unfold hypergeometric N arg
  rw [evG, show 2-(2-p) = p by ring, show -t/(-t-1) = t/(1+t) by
    rw [show -t-1 = -(1+t) by ring, neg_div_neg_eq],sub_neg_eq_add, add_comm (1:ℂ) p]
  rw [show -(p+1)*(Real.log (1+t):ℂ) =
    -p*(Real.log (1+t):ℂ) + -(Real.log (1+t):ℂ) by ring,
    Complex.exp_add,Complex.exp_neg,← Complex.ofReal_exp,Real.exp_log (by linarith)]
  push_cast
  have h : (1:ℂ)+t ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)+t ≠ 0)
  field_simp

lemma den_nonzero (z t : ℝ) (ht : 0 ≤ t) (hf : F z (arg t) ≠ 0) :
    denominator (quadraticRoot z) (-t) ≠ 0 := by
  have h := (evaluate _ _ _ (root_id z) (arg_norm ht)).1
  rw [denom]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  intro eq
  rw [eq, mul_zero] at h
  exact hf (Complex.ofReal_eq_zero.mp h)

lemma ratio (z t : ℝ) (ht : 0 ≤ t) (hd : denominator (quadraticRoot z) (-t) ≠ 0) :
    (1+(t:ℂ))*quotient (quadraticRoot z) (-t) * (F z (arg t):ℂ) =
      (M z (arg t):ℂ) := by
  obtain ⟨u,v⟩ := evaluate _ _ _ (root_id z) (arg_norm ht)
  rw [u,v,quotient, ← mul_div_assoc,numer _ ht]
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hd).mpr
  rw [denom]
  ring

lemma coeff_bounds {z : ℝ} (hz : |z| ≤ 2) (n : ℕ) :
    |cf z n| ≤ 2 ∧ |cm z n| ≤ 1 := by
  induction n with
  | zero => norm_num [cf,cm,rows]
  | succ n ih =>
    have u := mul_le_mul hz ih.2 (abs_nonneg _) (by norm_num)
    have hf : |cf z (n+1)| ≤ 2 := by
      rw [cf_succ,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      apply (div_le_iff₀ (by positivity)).mpr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (a := (n:ℝ)) (Nat.cast_nonneg n)]
      linarith only [u,mul_le_mul_of_nonneg_left ih.1 (Nat.cast_nonneg (α:=ℝ) n)]
    refine ⟨hf,?_⟩
    rw [cm_succ,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2)]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (a := (n:ℝ)) (Nat.cast_nonneg n)]
    linarith only [hf,mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (α:=ℝ) n)]

def band := Set.Icc (0:ℝ) (7/10)

lemma geom {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 2) (n : ℕ)
    {x : ℝ} (hx : x ∈ band) : ‖u n * x^n‖ ≤ 2 * (7/10:ℝ)^n := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx.1]
  exact mul_le_mul (hu n) (pow_le_pow_left₀ hx.1 hx.2 _) (pow_nonneg hx.1 _) (by norm_num)

lemma geo_sum : Summable (fun n : ℕ => (7/10:ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma continuous_series {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 2) :
    ContinuousOn (fun x => ∑' n : ℕ, u n * x^n) band :=
  continuousOn_tsum (fun n => by fun_prop) (geo_sum.mul_left 2)
    (fun n _ hx => geom hu n hx)

lemma rest {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 2) {x : ℝ} (hx : x ∈ band) :
    |(∑' n : ℕ, u n * x^n) - ∑ n ∈ range 40, u n * x^n| ≤ 1/100000 := by
  have h : Summable (fun n => u n * x^n) :=
    Summable.of_norm_bounded (geo_sum.mul_left 2) (fun n => geom hu n hx)
  rw [← h.sum_add_tsum_nat_add 40, add_sub_cancel_left, ← Real.norm_eq_abs]
  have q : Summable (fun n : ℕ => ‖u (n+40) * x^(n+40)‖) :=
    (summable_nat_add_iff 40).mpr h.norm
  refine (norm_tsum_le_tsum_norm q).trans ?_
  have t := geo_sum.mul_left (2*(7/10:ℝ)^40)
  refine (q.tsum_le_tsum (fun n => (geom hu (n+40) hx).trans ?_) t).trans ?_
  · rw [pow_add]
    exact le_of_eq (by ring)
  · rw [geo_sum.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

lemma cm_le {z : ℝ} (hz : |z| ≤ 2) (n : ℕ) : |cm z n| ≤ 2 :=
  (coeff_bounds hz n).2.trans (by norm_num)

lemma contF {z : ℝ} (hz : |z| ≤ 2) : ContinuousOn (F z) band :=
  continuous_series (fun n => (coeff_bounds hz n).1)
lemma contM {z : ℝ} (hz : |z| ≤ 2) : ContinuousOn (M z) band :=
  continuous_series (cm_le hz)

def D (z x : ℝ) := F z x * F (-z) x
def W (z x : ℝ) := M z x * F (-z) x + M (-z) x * F z x

lemma contD {z : ℝ} (hz : |z| ≤ 2) : ContinuousOn (D z) band :=
  (contF hz).mul (contF (z := -z) (by rwa [abs_neg]))

lemma contW {z : ℝ} (hz : |z| ≤ 2) : ContinuousOn (W z) band := by
  have hn : |-z| ≤ 2 := by rwa [abs_neg]
  exact ((contM hz).mul (contF hn)).add ((contM hn).mul (contF hz))

lemma D_zero (z : ℝ) : D z 0 = 1 := by
  have f (a : ℝ) : F a 0 = 1 := by
    unfold F
    rw [tsum_eq_single 0]
    · simp [cf,rows]
    · intro n h
      simp [zero_pow h]
  rw [D,f,f,mul_one]

/-! ## Outward rounded intervals with a fixed integer denominator -/

structure Box where
  lo : ℤ
  hi : ℤ

def unitScale : ℤ := 34500000000

namespace Box

def Holds (u : Box) (a : ℝ) : Prop :=
  (u.lo : ℝ) ≤ unitScale * a ∧ (unitScale : ℝ) * a ≤ u.hi

def one : Box := ⟨unitScale,unitScale⟩
def zero : Box := ⟨0,0⟩
def plus (u v : Box) : Box := ⟨u.lo + v.lo, u.hi + v.hi⟩
def neg (u : Box) : Box := ⟨-u.hi,-u.lo⟩
def scale (n : ℕ) (u : Box) : Box := ⟨n*u.lo,n*u.hi⟩
def divide (n : ℕ) (u : Box) : Box := ⟨u.lo / n, u.hi / n + 1⟩
def times (u v : Box) : Box :=
  let a := u.lo*v.lo
  let b := u.lo*v.hi
  let c := u.hi*v.lo
  let d := u.hi*v.hi
  ⟨min (min a b) (min c d) / unitScale, max (max a b) (max c d) / unitScale + 1⟩

lemma scale_pos : (0:ℝ) < unitScale := by norm_num [unitScale]
lemma holds_one : one.Holds 1 := by simp [one,Holds]
lemma holds_zero : zero.Holds 0 := by simp [zero,Holds]

variable {u v : Box} {a b : ℝ}

lemma Holds.plus (ha : u.Holds a) (hb : v.Holds b) : (u.plus v).Holds (a+b) := by
  simp only [Holds,Box.plus,Int.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma Holds.neg (ha : u.Holds a) : u.neg.Holds (-a) := by
  simp only [Holds,Box.neg,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma Holds.scale (ha : u.Holds a) (n : ℕ) : (Box.scale n u).Holds (n*a) := by
  simp only [Holds,Box.scale,Int.cast_mul,Int.cast_natCast]
  rw [mul_left_comm (unitScale:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)⟩

lemma round {s l h : ℤ} {t : ℝ} (hs : 0 < s)
    (hl : (l:ℝ) ≤ t * s) (hu : t * s ≤ (h:ℝ)) :
    ((l / s : ℤ):ℝ) ≤ t ∧ t ≤ ((h / s + 1 : ℤ):ℝ) := by
  have hsr : (0:ℝ) < s := by exact_mod_cast hs
  have lo : ((l / s : ℤ):ℝ) * s ≤ (l : ℝ) := by
    exact_mod_cast Int.ediv_mul_le l hs.ne'
  have hi : (h:ℝ) < ((h / s + 1 : ℤ):ℝ) * s := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self h hs
  exact ⟨le_of_mul_le_mul_right (lo.trans hl) hsr,
    le_of_mul_le_mul_right (hu.trans hi.le) hsr⟩

lemma Holds.divide (ha : u.Holds a) (n : ℕ) (hn : 0 < n) :
    (Box.divide n u).Holds (a/n) := by
  have en : ((unitScale:ℝ) * (a/n)) * ((n:ℤ):ℝ) = unitScale*a := by
    push_cast
    field_simp
  exact round (by exact_mod_cast hn : 0 < (n:ℤ)) (by rw [en]; exact ha.1)
    (by rw [en]; exact ha.2)

lemma linear_range {x l h L H : ℝ} (y : ℝ) (hx : l ≤ x) (hx' : x ≤ h)
    (lo : L ≤ l*y) (lo' : L ≤ h*y) (hi : l*y ≤ H) (hi' : h*y ≤ H) :
    L ≤ x*y ∧ x*y ≤ H := by
  rcases le_total 0 y with hy|hy
  · exact ⟨lo.trans (mul_le_mul_of_nonneg_right hx hy),
      (mul_le_mul_of_nonneg_right hx' hy).trans hi'⟩
  · exact ⟨lo'.trans (mul_le_mul_of_nonpos_right hx' hy),
      (mul_le_mul_of_nonpos_right hx hy).trans hi⟩

lemma Holds.times (ha : u.Holds a) (hb : v.Holds b) : (u.times v).Holds (a*b) := by
  let l := min (min (u.lo*v.lo) (u.lo*v.hi)) (min (u.hi*v.lo) (u.hi*v.hi))
  let h := max (max (u.lo*v.lo) (u.lo*v.hi)) (max (u.hi*v.lo) (u.hi*v.hi))
  have edge (c : ℤ) (hc : c = u.lo ∨ c = u.hi) :
      (l:ℝ) ≤ (c:ℝ) * (unitScale*b) ∧ (c:ℝ)*(unitScale*b) ≤ h := by
    rw [mul_comm (c:ℝ)]
    apply linear_range _ hb.1 hb.2
    all_goals
      rcases hc with rfl|rfl <;>
        simp [l,h,Int.cast_min,Int.cast_max,Int.cast_mul,
          mul_comm (v.lo:ℝ),mul_comm (v.hi:ℝ)]
  have L := edge u.lo (.inl rfl)
  have H := edge u.hi (.inr rfl)
  have bds := linear_range _ ha.1 ha.2 L.1 H.1 L.2 H.2
  rw [show (unitScale:ℝ)*a*(unitScale*b) = (unitScale*(a*b))*unitScale by ring] at bds
  exact round (s := unitScale) (by decide) bds.1 bds.2

lemma Holds.pos (ha : u.Holds a) (h : 0 < u.lo) : 0 < a := by
  have q : (0:ℝ) < u.lo := by exact_mod_cast h
  exact pos_of_mul_pos_right (q.trans_le ha.1) scale_pos.le

lemma Holds.negative (ha : u.Holds a) (h : u.hi < 0) : a < 0 := by
  have q : (u.hi:ℝ) < 0 := by exact_mod_cast h
  exact neg_of_mul_neg_right (ha.2.trans_lt q) scale_pos.le

end Box

/-! ## Certified accumulation of the two real series -/

structure State where
  f : Box
  m : Box
  w : Box
  a : Box
  b : Box

def step (Z X : Box) (n : ℕ) (r : State) : State :=
  let f := Box.divide (n+1) ((Box.scale n r.f).plus (Z.times r.m).neg)
  let m := Box.divide (n+2) (f.plus (Box.scale n r.m))
  ⟨f, m, r.w.times X, r.a.plus (r.f.times r.w), r.b.plus (r.m.times r.w)⟩

def loop (Z X : Box) : ℕ → State
  | 0 => ⟨.one,.one,.one,.zero,.zero⟩
  | n+1 => step Z X n (loop Z X n)

variable {Z X : Box} {z x : ℝ}

lemma loop_ok (hZ : Z.Holds z) (hX : X.Holds x) (n : ℕ) :
    let r := loop Z X n
    r.f.Holds (cf z n) ∧ r.m.Holds (cm z n) ∧ r.w.Holds (x^n) ∧
    r.a.Holds (∑ j ∈ range n, cf z j * x^j) ∧ r.b.Holds (∑ j ∈ range n, cm z j * x^j) := by
  induction n with
  | zero =>
    simp only [loop,pow_zero,range_zero,sum_empty]
    exact ⟨Box.holds_one,Box.holds_one,Box.holds_one,Box.holds_zero,Box.holds_zero⟩
  | succ n ih =>
    obtain ⟨hf,hm,hw,ha,hb⟩ := ih
    let r := loop Z X n
    have hf' : (step Z X n r).f.Holds (cf z (n+1)) := by
      rw [cf_succ,sub_eq_add_neg]
      simpa only [step,r,Nat.cast_add,Nat.cast_one] using
        ((hf.scale n).plus (hZ.times hm).neg).divide (n+1) (by omega)
    have hm' : (step Z X n r).m.Holds (cm z (n+1)) := by
      rw [cm_succ]
      simpa only [step,r,Nat.cast_add,Nat.cast_ofNat] using
        (hf'.plus (hm.scale n)).divide (n+2) (by omega)
    simp only [loop,sum_range_succ,pow_succ]
    exact ⟨hf',hm',hw.times hX,ha.plus (hf.times hw),hb.plus (hm.times hw)⟩

def err : Box := ⟨-345000,345000⟩

lemma widen {u : ℕ → ℝ} {B : Box} (hu : ∀ n, |u n| ≤ 2)
    (hx : x ∈ band) (hb : B.Holds (∑ j ∈ range 40, u j * x^j)) :
    (err.plus B).Holds (∑' j : ℕ, u j * x^j) := by
  have r := abs_le.mp (rest hu hx)
  have e : err.Holds ((∑' j : ℕ, u j * x^j) - ∑ j ∈ range 40, u j * x^j) := by
    norm_num [err, Box.Holds, unitScale]
    constructor <;> linarith [r.1,r.2]
  simpa only [sub_add_cancel] using e.plus hb

def seriesBox (Z X : Box) : Box × Box :=
  let s := loop Z X 40
  (err.plus s.a,err.plus s.b)

lemma series_ok (hZ : Z.Holds z) (hX : X.Holds x) (hz : |z| ≤ 2) (hx : x ∈ band) :
    (seriesBox Z X).1.Holds (F z x) ∧ (seriesBox Z X).2.Holds (M z x) := by
  obtain ⟨_,_,_,ha,hb⟩ := loop_ok hZ hX 40
  exact ⟨widen (fun j => (coeff_bounds hz j).1) hx ha, widen (cm_le hz) hx hb⟩

def checkW (Z X : Box) : Bool :=
  let a := seriesBox Z X
  let b := seriesBox Z.neg X
  decide (0 < ((a.2.times b.1).plus (b.2.times a.1)).lo)

def checkD (Z X : Box) : Bool :=
  decide (((seriesBox Z X).1.times (seriesBox Z.neg X).1).hi < 0)

lemma W_ok (hZ : Z.Holds z) (hX : X.Holds x) (hz : |z| ≤ 2) (hx : x ∈ band)
    (h : checkW Z X) : 0 < W z x := by
  obtain ⟨hf,hm⟩ := series_ok hZ hX hz hx
  obtain ⟨hg,hn⟩ := series_ok hZ.neg hX (by rwa [abs_neg]) hx
  exact ((hm.times hg).plus (hn.times hf)).pos (of_decide_eq_true h)

lemma D_ok (hZ : Z.Holds z) (hX : X.Holds x) (hz : |z| ≤ 2) (hx : x ∈ band)
    (h : checkD Z X) : D z x < 0 := by
  have hf := (series_ok hZ hX hz hx).1
  have hg := (series_ok hZ.neg hX (by rwa [abs_neg]) hx).1
  exact (hf.times hg).negative (of_decide_eq_true h)

def chain (p : Box → Bool) (a b : ℤ) : List ℤ → Bool
  | [] => p ⟨a,b⟩
  | m::ms => p ⟨a,m⟩ && chain p m b ms

lemma chain_ok {p : Box → Bool} {a b : ℤ} {cuts : List ℤ}
    (h : chain p a b cuts) (hx : Box.Holds ⟨a,b⟩ x) : ∃ B : Box, B.Holds x ∧ p B := by
  induction cuts generalizing a with
  | nil => exact ⟨_,hx,h⟩
  | cons m ms ih =>
    rw [chain,Bool.and_eq_true] at h
    rcases le_total ((unitScale:ℝ)*x) (m:ℝ) with hl|hr
    · exact ⟨⟨a,m⟩,⟨hx.1,hl⟩,h.1⟩
    · exact ih h.2 ⟨hr,hx.2⟩

/-! ## The three uniform signs

The cuts are in units of 1/34500000000. Each computation covers both
endpoints of every subinterval and the entire continuum in between.
-/

def twoBox : Box := ⟨69000000000,69000000000⟩
def endBox : Box := ⟨24000000000,24000000000⟩

def zCuts : List ℤ :=
  [17250000000, 34500000000, 43125000000, 47437500000, 51750000000, 53906250000,
   56062500000, 58218750000, 60375000000, 61453125000, 62531250000, 63609375000,
   64148437500, 64687500000, 65226562500, 65765625000, 66304687500, 66574218750,
   66843750000, 67113281250, 67382812500, 67652343750, 67787109375, 67921875000,
   68056640625, 68191406250, 68326171875, 68393554687, 68460937500, 68528320312,
   68595703125, 68663085937, 68730468750, 68764160156, 68797851562, 68831542968,
   68865234375, 68898925781, 68932617187, 68949462890, 68966308593, 68983154296]

def xCuts : List ℤ :=
  [18443750000, 18487500000, 18575000000, 18750000000, 19100000000, 19800000000,
   21200000000]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma z_sign : chain (fun B => checkW B endBox) 0 69000000000 zCuts := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma small_sign : checkW twoBox ⟨0,18400000000⟩ := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma large_sign : chain (checkD twoBox) 18400000000 24000000000 xCuts := by
  decide +kernel

lemma two_ok : twoBox.Holds 2 := by norm_num [Box.Holds,twoBox,unitScale]

lemma end_W {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2) : 0 < W z (16/23) := by
  have hzB : Box.Holds ⟨0,69000000000⟩ z := by
    norm_num [Box.Holds,unitScale]
    constructor <;> linarith
  obtain ⟨B,hB,h⟩ := chain_ok z_sign hzB
  exact W_ok hB (show endBox.Holds (16/23) by norm_num [Box.Holds,endBox,unitScale])
    ((abs_of_nonneg hz).trans_le hz') (by norm_num [band]) h

lemma small_W {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8/15) : 0 < W 2 x := by
  refine W_ok two_ok ?_ (by norm_num) ⟨hx,by linarith⟩ small_sign
  norm_num [Box.Holds,unitScale]
  constructor <;> linarith

lemma large_D {x : ℝ} (hx : 8/15 ≤ x) (hx' : x ≤ 16/23) : D 2 x < 0 := by
  have hxB : Box.Holds ⟨18400000000,24000000000⟩ x := by
    norm_num [Box.Holds,unitScale]
    constructor <;> linarith
  obtain ⟨B,hB,h⟩ := chain_ok large_sign hxB
  exact D_ok two_ok hB (by norm_num) ⟨by linarith,by linarith⟩ h

/-! ## Moving the split with the spectral parameter fixed -/

def seg := Set.Icc (0:ℝ) (8/7)

lemma left_arg {s : ℝ} (hs : s ∈ seg) : arg s ∈ Set.Icc (0:ℝ) (8/15) := by
  obtain ⟨hl,hu⟩ := hs
  unfold arg
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma right_arg {s : ℝ} (hs : s ∈ seg) : arg (16/7-s) ∈ Set.Icc (8/15:ℝ) (16/23) := by
  obtain ⟨hl,hu⟩ := hs
  unfold arg
  have hp : 0 < 1+(16/7-s) := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

def P (s : ℝ) : ℝ :=
  let t := 16/7-s
  s * W 2 (arg s) * D 2 (arg t) + t * W 2 (arg t) * D 2 (arg s)

lemma contP : ContinuousOn P seg := by
  have ca : ContinuousOn arg seg :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun _ hs => ne_of_gt (add_pos_of_pos_of_nonneg one_pos hs.1)
  have cb : ContinuousOn (fun s => arg (16/7-s)) seg := by
    have ct : ContinuousOn (fun s : ℝ => 16/7-s) seg := by fun_prop
    exact ct.div (continuousOn_const.add ct) fun s hs => by
      change 1+(16/7-s) ≠ 0
      linarith [hs.2]
  have ma : Set.MapsTo arg seg band := fun s hs =>
    ⟨(left_arg hs).1,le_trans (left_arg hs).2 (by norm_num)⟩
  have mb : Set.MapsTo (fun s => arg (16/7-s)) seg band := fun s hs =>
    ⟨le_trans (by norm_num) (right_arg hs).1,le_trans (right_arg hs).2 (by norm_num)⟩
  have w := contW (z:=2) (by norm_num)
  have d := contD (z:=2) (by norm_num)
  exact ((continuousOn_id.mul (w.comp ca ma)).mul (d.comp cb mb)).add
    (((continuousOn_const.sub continuousOn_id).mul (w.comp cb mb)).mul (d.comp ca ma))

lemma arg_end : arg (16/7) = 16/23 := by norm_num [arg]

lemma P_left : 0 < P 0 := by
  have h := end_W (z:=2) (by norm_num) le_rfl
  unfold P
  simp only [sub_zero,zero_mul,zero_add,show arg 0 = 0 by norm_num [arg],D_zero,mul_one,arg_end]
  exact mul_pos (by norm_num) h

lemma P_right : P (8/7) < 0 := by
  have h := small_W (x:=8/15) (by norm_num) le_rfl
  have k := large_D (x:=8/15) le_rfl (by norm_num)
  have m := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<8/7) h) k
  unfold P
  simp only [show (16/7:ℝ)-8/7 = 8/7 by norm_num,show arg (8/7) = 8/15 by norm_num [arg]]
  exact add_neg m m

lemma split_exists :
    ∃ s ∈ Set.Ioo (0:ℝ) (8/7), P s = 0 ∧ D 2 (arg s) ≠ 0 ∧ D 2 (arg (16/7-s)) ≠ 0 := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 8/7)
    contP (show 0 ∈ Set.Icc (P (8/7)) (P 0) from ⟨P_right.le,P_left.le⟩)
  have hp := lt_of_le_of_ne hs.1 (by rintro rfl; exact P_left.ne he.symm)
  have hu := lt_of_le_of_ne hs.2 (by rintro rfl; exact P_right.ne he)
  have hd := large_D (right_arg hs).1 (right_arg hs).2
  refine ⟨s,⟨hp,hu⟩,he,?_,hd.ne⟩
  intro hz
  have hw := small_W (left_arg hs).1 (left_arg hs).2
  have hn := mul_neg_of_pos_of_neg (mul_pos hp hw) hd
  simp only [P,hz,mul_zero,add_zero] at he
  exact hn.ne he

/-! ## Restoring the quotients, with the poles excluded -/

def T (z t : ℝ) : ℂ :=
  (((-t)^2 - (-t) : ℝ) : ℂ) *
    (quotient (quadraticRoot z) (-t) + quotient (quadraticRoot (-z)) (-t))

lemma T_mul {z t : ℝ} (ht : 0 ≤ t)
    (h : denominator (quadraticRoot z) (-t) ≠ 0)
    (k : denominator (quadraticRoot (-z)) (-t) ≠ 0) :
    T z t * (D z (arg t):ℂ) = ((t * W z (arg t) : ℝ):ℂ) := by
  unfold T D W
  push_cast
  linear_combination
    (t:ℂ) * (F (-z) (arg t):ℂ) * ratio z t ht h +
    (t:ℂ) * (F z (arg t):ℂ) * ratio (-z) t ht k

lemma den_pair {z t : ℝ} (ht : 0 ≤ t) (hd : D z (arg t) ≠ 0) :
    denominator (quadraticRoot z) (-t) ≠ 0 ∧
    denominator (quadraticRoot (-z)) (-t) ≠ 0 :=
  ⟨den_nonzero _ _ ht (left_ne_zero_of_mul hd),den_nonzero _ _ ht (right_ne_zero_of_mul hd)⟩

lemma no_end {c : ℝ} (hc : c ∈ positiveZeros (-(16/7)) 0) (hu : c ≤ Real.sqrt 2) : False := by
  obtain ⟨hp,_,_,h,k,e⟩ := hc
  rw [sub_zero] at h k
  have hsq : c^2 ≤ 2 := (pow_le_pow_left₀ hp.le hu 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hw := end_W (sq_nonneg c) hsq
  have hT : T (c^2) (16/7) = 0 := by
    simpa only [value,sub_zero,zero_pow (by decide : 2 ≠ 0),sub_self,
      Complex.ofReal_zero,zero_mul,zero_add,T] using e
  have ht := T_mul (by norm_num : (0:ℝ) ≤ 16/7) h k
  rw [hT,zero_mul,arg_end] at ht
  exact (mul_pos (by norm_num : (0:ℝ)<16/7) hw).ne (Complex.ofReal_eq_zero.mp ht.symm).symm

lemma split_zero {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) (8/7)) (hp : P s = 0)
    (hd : D 2 (arg s) ≠ 0) (hd' : D 2 (arg (16/7-s)) ≠ 0) :
    Real.sqrt 2 ∈ positiveZeros (-(16/7)) (-s) := by
  let t := 16/7-s
  have ht : 0 ≤ t := by unfold t; linarith [hs.2]
  have hb : -(16/7) - (-s) = -t := by unfold t; ring
  have hz : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨h,k⟩ := den_pair hs.1.le hd
  obtain ⟨h',k'⟩ := den_pair ht hd'
  refine ⟨by positivity,?_⟩
  dsimp only
  rw [hb,hz]
  refine ⟨h,k,h',k',?_⟩
  have hv : value (-(16/7)) (-s) (Real.sqrt 2) = T 2 s + T 2 t := by
    simp only [value,hb,hz,T]
  rw [hv]
  have he : (s * W 2 (arg s) * D 2 (arg t) + t * W 2 (arg t) * D 2 (arg s) : ℝ) = 0 := hp
  have he' := congrArg Complex.ofReal he
  have h₁ := T_mul hs.1.le h k
  have h₂ := T_mul ht h' k'
  push_cast at he' h₁ h₂
  have hd₁ : (D 2 (arg s):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hd₂ : (D 2 (arg t):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd'
  apply mul_right_cancel₀ (mul_ne_zero hd₁ hd₂)
  linear_combination (D 2 (arg t):ℂ) * h₁ + (D 2 (arg s):ℂ) * h₂ + he'

end SplitGauss
end

open SplitGauss OMA.S_mo_291587 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291587.main) := by
  intro h
  obtain ⟨c₀,h₀,hm⟩ := h (-(16/7)) (by norm_num)
  obtain ⟨s,hs,hp,hd,hd'⟩ := split_exists
  have ha : -s ∈ Set.Icc (-(16/7:ℝ)/2) 0 :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨c,hc,hmin⟩ := hm (-s) ha
  have hu := hmin.trans (hc.2 (split_zero hs hp hd hd'))
  exact no_end h₀.1 hu
