import FormalConjectures.GreensOpenProblems.«84»
import Mathlib
/-! -/
noncomputable section

namespace a7

open Real (exp abs_cos_le_one abs_sin_le_one analyticAt_sin continuous_cos continuous_sin
  continuous_sinc cos cos_add_int_mul_two_pi cos_int_mul_two_pi_sub cos_neg
  cos_nonneg_of_mem_Icc exp_log hasDerivAt_sin log log_nonneg log_two_lt_d9 norm_eq_abs
  one_le_sqrt pi_gt_d2 pi_lt_d2 pi_lt_four pi_ne_zero pi_pos sin sin_add_pi
  sin_eq_zero_iff_of_lt_of_lt sin_ge_sub_cube sin_le sin_le_sin_of_le_of_le_pi_div_two
  sin_neg sin_nonneg_of_nonneg_of_le_pi sin_pi_div_two sin_pi_sub
  sin_pos_of_pos_of_lt_pi sin_zero sinc sinc_eq_dslope sinc_neg sinc_of_ne_zero sq_sqrt
  sqrt sqrt_le_iff sqrt_le_sqrt sqrt_mul sqrt_nonneg sqrt_pos sqrt_sq sqrt_sq_eq_abs
  tendsto_sqrt_atTop)
open Finset (range univ sum_empty mul_sum sum_mul abs_sum_le_sum_abs card_le_one card_union_le mem_filter orderIsoOfFin sum_add_distrib
  sum_attach sum_bij sum_congr sum_div sum_eq_single sum_eq_zero sum_image sum_le_sum
  sum_neg_distrib sum_range_add sum_range_sub sum_range_succ sum_sub_distrib sum_subtype
  sum_union)
open Polynomial (card_roots' coeff_C_mul coeff_X_pow_mul' coeff_add coeff_eq_zero_of_degree_lt
  coeff_monomial coeff_one coeff_sub degree_eq_of_le_of_coeff_ne_zero
  degree_le_iff_coeff_zero derivative eval_X eval_add eval_eq_sum eval_finsetSum
  eval_monomial eval_mul eval_pow eval_sub lcoeff lcoeff_apply mem_rootSet mem_roots
  mem_support_iff monomial natDegree_eq_of_le_of_coeff_ne_zero
  natDegree_le_iff_coeff_eq_zero natDegree_mul_le natDegree_sub_le sum_def)
open Complex (abs_im_le_norm abs_re_le_norm add_re exp_nat_mul imLm mul_im mul_re normSq
  normSq_apply normSq_eq_norm_sq norm_I norm_exp_ofReal_mul_I norm_natCast ofRealCLM
  ofReal_im ofReal_re re reCLM reLm sq_norm)
open Fintype (card_coe card_fin card_sum)
open intervalIntegral (integral_add_adjacent_intervals integral_comp_add_right integral_comp_sub_right
  integral_eq_sub_of_hasDerivAt integral_mono_on norm_integral_le_of_norm_le_const)
open Filter (atTop eventually_ge_atTop)
open scoped Real BigOperators
open Nat (two_pow_pos pow_le_pow_right sub_le le_succ_of_le le_sub_one_of_lt)
open Classical (choose choose_spec decPred)
open Function (iterate_succ_apply' iterate_zero_apply Injective)
abbrev j6 (a b : ℝ) := Real.continuous_sinc.intervalIntegrable (μ := MeasureTheory.volume) a b
abbrev j7 {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} := Finset.mem_filter (s := s) (p := p) (a := a)
abbrev iC {a b c : ℝ} := mul_le_mul_of_nonneg_left (a := a) (b := b) (c := c)
abbrev iD {a b c : ℝ} := mul_le_mul_of_nonneg_right (a := a) (b := b) (c := c)
abbrev iE {a b c : ℝ} := div_le_div_of_nonneg_right (a := a) (b := b) (c := c)
abbrev iF {a : ℝ} := abs_of_nonneg (a := a)
abbrev iG {α : Type*} [Preorder α] {a b c : α} := @lt_of_lt_of_le α _ a b c
abbrev iH {α : Type*} [Preorder α] {a b c : α} := @lt_of_le_of_lt α _ a b c
abbrev iI (x : ℝ) := sqrt_nonneg x
abbrev iJ {x : ℝ} := sq_sqrt (x := x)
abbrev iK {a b : ℝ} := mul_nonneg (a := a) (b := b)
abbrev iL {a b : ℝ} := div_nonneg (a := a) (b := b)
abbrev iM {a b : ℝ} := div_pos (a := a) (b := b)
abbrev iN {a b c : ℝ} := div_le_iff₀ (a := a) (b := b) (c := c)
abbrev iO (a : ℝ) := sq_nonneg a
abbrev iP (a : ℝ) := abs_nonneg a
abbrev iQ {E : Type*} [SeminormedAddCommGroup E] (x : E) := norm_nonneg x
abbrev iR (a b : ℝ) := abs_add_le a b
abbrev iS (a b : ℝ) := abs_sub_comm a b
abbrev iT (a b : ℝ) := abs_mul a b
abbrev iU {a b : ℝ} := sub_le_sub_right (a := a) (b := b)
abbrev iV {α : Type*} [LinearOrder α] {a b : α} := @lt_of_not_ge α _ a b
abbrev iW {x y : ℝ} := sin_le_sin_of_le_of_le_pi_div_two (x := x) (y := y)
abbrev iX {x : ℝ} := sinc_of_ne_zero (x := x)
abbrev iY {ι : Type*} (f : ι → ℝ) (s : Finset ι) := Finset.abs_sum_le_sum_abs f s
abbrev iZ (x : ℝ) := Real.norm_eq_abs x
abbrev j0 := Real.pi_ne_zero
abbrev j1 := Real.pi_pos
abbrev j2 {α : Type*} [Preorder α] (a : α) := Filter.eventually_ge_atTop a
abbrev j3 {a b c : ℝ} {f : ℝ → ℝ} := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (a := a) (b := b) (c := c) (f := f)
abbrev j4 (n : ℕ) := Nat.two_pow_pos n
abbrev j5 {n m : ℕ} := Finset.mem_range (n := n) (m := m)

section
namespace a0

def ck (p : Polynomial ℂ) : Polynomial ℂ := Polynomial.X * p.derivative
@[simp] lemma co (p : Polynomial ℂ) (z : ℂ) : (ck p).eval z = z * p.derivative.eval z := by simp [ck]

lemma eJ
    {p : Polynomial ℂ} {n : ℕ} (s : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ M) (r : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(ck^[r] p).eval z‖ ≤ (n : ℝ) ^ r * M := by
  have k : ∀ {q : Polynomial ℂ} {K : ℝ}, q.natDegree ≤ n → (∀ w : ℂ, ‖w‖ = 1 → ‖q.eval w‖ ≤ K) →
      ∀ {w : ℂ}, ‖w‖ = 1 → ‖q.derivative.eval w‖ ≤ (n : ℝ) * K := fun {q K} hqd hqK {w} hw ↦ by
    by_cases hn : n = 0
    · subst n; rw [Polynomial.derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hqd)]; simp
    have q5 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have f : ∀ {u : ℂ}, ‖u‖ ≤ 1 → ‖(q.reflect n).eval u‖ ≤ K := fun {u} hu ↦ by
      have y (v : ℂ) (g : ‖v‖ = 1) : ‖(q.reflect n).eval v‖ ≤ K := by
        have j : v ≠ 0 := fun h ↦ by simp [h] at g
        let iv : Invertible v⁻¹ := invertibleOfNonzero (inv_ne_zero j)
        have hr : (q.reflect n).eval v * (v⁻¹) ^ n = q.eval v⁻¹ := by
          simpa [invOf_eq_inv] using (@Polynomial.eval₂_reflect_mul_pow ℂ _ ℂ _ (RingHom.id ℂ) v⁻¹ iv n q hqd)
        have := congrArg norm hr; rw [norm_mul, norm_pow, norm_inv, g, inv_one, one_pow, mul_one] at this
        rw [this]; exact hqK v⁻¹ (by simp [g])
      by_cases h1 : ‖u‖ = 1
      · exact y u h1
      · exact Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
          ((q.reflect n).differentiableOn.diffContOnCl_ball Set.Subset.rfl)
          (fun v g ↦ y v (by simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere g))
          (subset_closure (by simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne hu h1))
    by_contra hb; rw [not_le] at hb
    have qb : w ≠ 0 := fun h ↦ by simp [h] at hw
    let β : ℂ := q.derivative.eval w / ((n : ℂ) * w ^ (n - 1))
    have hβn : ‖β‖ = ‖q.derivative.eval w‖ / (n : ℝ) := by simp [β, norm_pow, hw]
    have hβM : K < ‖β‖ := by rw [hβn, lt_div_iff₀ q5]; linarith
    let P : Polynomial ℂ := q - Polynomial.C β * Polynomial.X ^ n
    have c : q.coeff n ≠ β := fun q8 ↦ by
      have h0 := f (u := 0) (by norm_num)
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero, q8] at h0; linarith
    have l : 0 < P.natDegree := (Nat.pos_of_ne_zero hn).trans_le
      (Polynomial.le_natDegree_of_ne_zero (by simpa [P, Polynomial.coeff_C_mul_X_pow] using sub_ne_zero.mpr c))
    have qa : w ∈ P.derivative.rootSet ℂ := by
      rw [mem_rootSet]; refine ⟨Polynomial.derivative_ne_zero.mpr l.ne', ?_⟩
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow, Polynomial.coe_aeval_eq_eval,
        eval_sub, Polynomial.eval_C, Polynomial.eval_X_pow, eval_mul]
      have t : (n : ℂ) * w ^ (n - 1) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) (pow_ne_zero _ qb)
      dsimp [β]; field_simp [t]; ring
    have b : P.rootSet ℂ ⊆ Metric.ball 0 1 := fun v g ↦ by
      rw [mem_rootSet] at g
      have q9 : q.eval v = β * v ^ n := sub_eq_zero.mp (by simpa [P, Polynomial.coe_aeval_eq_eval] using g.2)
      have q6 : ‖v‖ < 1 := iV fun q3 ↦ by
        have j : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        let iv : Invertible v := invertibleOfNonzero j
        have hr : (q.reflect n).eval v⁻¹ * v ^ n = q.eval v := by
          simpa [invOf_eq_inv] using (@Polynomial.eval₂_reflect_mul_pow ℂ _ ℂ _ (RingHom.id ℂ) v iv n q hqd)
        have d : ‖q.eval v‖ ≤ K * ‖v‖ ^ n := by
          rw [← hr, norm_mul, norm_pow]; exact iD (f (by rw [norm_inv]; exact (inv_le_one₀ (by linarith)).2 q3)) (by positivity)
        rw [q9, norm_mul, norm_pow] at d
        have : ‖β‖ ≤ K := le_of_mul_le_mul_right d (pow_pos (by linarith) n)
        linarith
      simpa [Metric.mem_ball, dist_zero_right] using q6
    have qc : ‖w‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using convexHull_min b (convex_ball 0 1)
        (Polynomial.rootSet_derivative_subset_convexHull_rootSet (Polynomial.natDegree_pos_iff_degree_pos.mp l) qa)
    linarith
  have a : ∀ m, (ck^[m] p).natDegree ≤ n := fun m ↦ by
    induction m with
    | zero => exact s
    | succ m ih =>
      rw [iterate_succ_apply']
      by_cases h0 : (ck^[m] p).natDegree = 0
      · simp [ck, Polynomial.derivative_of_natDegree_zero h0]
      · exact (natDegree_mul_le.trans (by simp only [Polynomial.natDegree_X]; have := Polynomial.natDegree_derivative_le (ck^[m] p); omega)).trans ih
  induction r generalizing z with
  | zero => simpa using hM z hz
  | succ r ih =>
    rw [iterate_succ_apply', co, norm_mul, hz, one_mul]
    exact (k (a r) (fun w hw ↦ ih hw) hz).trans_eq (by rw [pow_succ]; ring)
end a0
end

open a0

section
namespace a3

def e5 (k : ℕ) (A B : ℂ) : ℂ := Complex.I ^ k * A + ((2 : ℂ) * Complex.I) ^ k * B

lemma cT {u v α beta : ℂ} (p : ‖u‖ = 1) (n : ‖v‖ = 1)
    (a : ‖α‖ ^ 2 + ‖beta‖ ^ 2 = 1) (D : Fin 4 → ℂ)
    (herror : ∀ k : Fin 4, ‖D k - e5 k (u * α) (v * beta)‖ ≤ 1 / 8) :
    ∃ k : Fin 4, 1 / 4 ≤ |(D k).re| := by
  let A := u * α; let B := v * beta
  have q : A.re ^ 2 + A.im ^ 2 + B.re ^ 2 + B.im ^ 2 = 1 := by
    have b : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1 := by simp only [A, B, norm_mul, p, n, one_mul]; exact a
    rw [sq_norm, sq_norm, normSq_apply, normSq_apply] at b; linarith
  by_contra hl; push Not at hl
  have c (k : Fin 4) : |(e5 k A B).re| ≤ 3 / 8 := by
    have b : |(D k).re - (e5 k A B).re| ≤ 1 / 8 := (abs_re_le_norm (D k - e5 k A B)).trans (herror k)
    have d : |(e5 k A B).re| ≤ |(D k).re| + |(D k).re - (e5 k A B).re| := by
      simpa using abs_sub (D k).re ((D k).re - (e5 k A B).re)
    linarith [hl k]
  have j := abs_le.mp (c ⟨0, by omega⟩); have b := abs_le.mp (c ⟨1, by omega⟩)
  have d := abs_le.mp (c ⟨2, by omega⟩); have h := abs_le.mp (c ⟨3, by omega⟩)
  simp only [e5, pow_zero, one_mul, pow_succ, add_re, mul_re, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, zero_sub, mul_one] at j b d h
  norm_num at j b d h
  have m : A.re ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by nlinarith
  have f : A.im ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by nlinarith
  have g : B.re ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
  have l : B.im ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
  linarith
end a3
end

section
open scoped ComplexConjugate

def gU (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
@[simp] lemma eN (θ : ℝ) : ‖gU θ‖ = 1 := by simp [gU, Complex.norm_exp]
@[simp] lemma gW (θ : ℝ) : gU θ ≠ 0 := by simp [gU]
@[simp] lemma gX (θ : ℝ) : gU (-θ) = (gU θ)⁻¹ := by simp [gU, Complex.exp_neg]

lemma gY (θ : ℝ) (k : ℕ) :
    gU θ ^ k = (cos (k * θ) : ℂ) + (sin (k * θ) : ℂ) * Complex.I := by
  rw [gU, ← exp_nat_mul, show (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    ← Complex.cos_add_sin_I]; simp

def bl (c a so : ℝ) : ℂ := ((1 + 2 * c : ℝ) : ℂ) + ((2 * (a + so) : ℝ) : ℂ) * Complex.I
@[simp] lemma bn (c a so : ℝ) : (bl c a so).re = 1 + 2 * c := by simp [bl]
@[simp] lemma bm (c a so : ℝ) : (bl c a so).im = 2 * (a + so) := by simp [bl]
lemma gO (c a so : ℝ) : 2 * |c| - 1 ≤ ‖bl c a so‖ := by
  have d : |1 + 2 * c| ≤ ‖bl c a so‖ := by simpa using abs_re_le_norm (bl c a so)
  have b : |2 * c| ≤ |1 + 2 * c| + 1 := by simpa using abs_sub (1 + 2 * c) 1
  rw [iT] at b; norm_num at b; linarith
lemma eC {n : ℕ} {c a so : ℝ} (f : 1 ≤ n)
    (h : |c| ≤ sqrt n) (d : |a| ≤ 6 * sqrt n) (b : |so| ≤ 2 ^ 10 * sqrt n) :
    ‖bl c a so‖ ≤ 2 ^ 12 * sqrt n := by
  have k : ‖bl c a so‖ ≤ |1 + 2 * c| + |2 * (a + so)| := by
    simpa [bl] using Complex.norm_le_abs_re_add_abs_im (bl c a so)
  have l : |1 + 2 * c| ≤ 1 + 2 * |c| := (iR _ _).trans (by rw [iT]; norm_num)
  have j : |2 * (a + so)| ≤ 2 * (|a| + |so|) := by
    rw [iT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [iR a so]
  have g : 1 ≤ sqrt n := by rw [one_le_sqrt]; exact_mod_cast f
  norm_num at b ⊢; linarith
lemma cg {n : ℕ} {c a so : ℝ}
    (d : |a| ≤ 6 * sqrt n) (f : 10 * sqrt n ≤ |so|) : 8 * sqrt n ≤ ‖bl c a so‖ := by
  have b : |2 * (a + so)| ≤ ‖bl c a so‖ := by simpa using abs_im_le_norm (bl c a so)
  have g : |so| ≤ |a + so| + |a| := by simpa using abs_sub (a + so) a
  rw [iT] at b; norm_num at b; linarith

mutual
  def fJ : ℕ → Polynomial ℂ
    | 0 => 1
    | t + 1 => fJ t + Polynomial.X ^ (2 ^ t) * fM t
  def fM : ℕ → Polynomial ℂ
    | 0 => 1
    | t + 1 => fJ t - Polynomial.X ^ (2 ^ t) * fM t
end

@[simp] lemma fL : fJ 0 = 1 := rfl
@[simp] lemma fO : fM 0 = 1 := rfl
@[simp] lemma fK (t : ℕ) : fJ (t + 1) = fJ t + Polynomial.X ^ (2 ^ t) * fM t := rfl
@[simp] lemma fN (t : ℕ) : fM (t + 1) = fJ t - Polynomial.X ^ (2 ^ t) * fM t := rfl
@[simp] lemma cq (t : ℕ) (z : ℂ) : (fJ (t + 1)).eval z = (fJ t).eval z + z ^ (2 ^ t) * (fM t).eval z := by simp
@[simp] lemma cr (t : ℕ) (z : ℂ) : (fM (t + 1)).eval z = (fJ t).eval z - z ^ (2 ^ t) * (fM t).eval z := by simp

lemma fQ (t : ℕ) {z : ℂ} (b : ‖z‖ = 1) :
    ‖(fJ t).eval z‖ ^ 2 + ‖(fM t).eval z‖ ^ 2 = (2 ^ (t + 1) : ℝ) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [cq, cr, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul]
    have a : normSq (z ^ (2 ^ t)) = 1 := by simp [normSq_eq_norm_sq, norm_pow, b]
    rw [a, one_mul, normSq_eq_norm_sq, normSq_eq_norm_sq, show (2 ^ (t + 1 + 1) : ℝ) = 2 * (2 ^ (t + 1) : ℝ) by rw [pow_succ]; ring]
    linarith
lemma eF (t : ℕ) {z : ℂ} (a : ‖z‖ = 1) : ‖(fJ t).eval z‖ ≤ sqrt (2 ^ (t + 1) : ℝ) := by
  nlinarith [fQ t a, iO ‖(fM t).eval z‖,
    iJ (show 0 ≤ (2 ^ (t + 1) : ℝ) by positivity), iI (2 ^ (t + 1) : ℝ)]
lemma eG (t : ℕ) {z : ℂ} (a : ‖z‖ = 1) : ‖(fM t).eval z‖ ≤ sqrt (2 ^ (t + 1) : ℝ) := by
  nlinarith [fQ t a, iO ‖(fJ t).eval z‖,
    iJ (show 0 ≤ (2 ^ (t + 1) : ℝ) by positivity), iI (2 ^ (t + 1) : ℝ)]
lemma fP (t : ℕ) :
    (∀ k < 2 ^ t, ((fJ t).coeff k = 1 ∨ (fJ t).coeff k = -1) ∧
                  ((fM t).coeff k = 1 ∨ (fM t).coeff k = -1)) ∧
    (∀ k, 2 ^ t ≤ k → (fJ t).coeff k = 0 ∧ (fM t).coeff k = 0) := by
  induction t with
  | zero =>
    refine ⟨fun k b ↦ ?_, fun k b ↦ ?_⟩
    · obtain rfl : k = 0 := by omega
      simp
    · have a : k ≠ 0 := by omega
      simp [coeff_one, a]
  | succ t ih =>
    have c : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by simp [pow_succ, mul_two]
    refine ⟨fun k b ↦ ?_, fun k b ↦ ?_⟩
    · rw [fK, fN, coeff_add, coeff_sub, coeff_X_pow_mul']
      by_cases hlow : k < 2 ^ t
      · rw [if_neg (by omega), add_zero, sub_zero]; exact ⟨(ih.1 k hlow).1, (ih.1 k hlow).1⟩
      · rw [if_pos (by omega), (ih.2 k (by omega)).1, zero_add, zero_sub]
        rcases (ih.1 (k - 2 ^ t) (by omega)).2 with h | h <;> rw [h] <;> simp
    · rw [fK, fN, coeff_add, coeff_sub, coeff_X_pow_mul',
        if_pos (by omega), (ih.2 k (by omega)).1, (ih.2 (k - 2 ^ t) (by omega)).2]; simp
lemma bI {t k : ℕ} (a : k < 2 ^ t) : (fJ t).coeff k = 1 ∨ (fJ t).coeff k = -1 := ((fP t).1 k a).1
lemma bM {t k : ℕ} (a : k < 2 ^ t) : (fM t).coeff k = 1 ∨ (fM t).coeff k = -1 := ((fP t).1 k a).2
lemma bJ {t k : ℕ} (a : 2 ^ t ≤ k) : (fJ t).coeff k = 0 := ((fP t).2 k a).1
lemma bN {t k : ℕ} (a : 2 ^ t ≤ k) : (fM t).coeff k = 0 := ((fP t).2 k a).2
lemma er (t : ℕ) : (fJ t).natDegree = 2 ^ t - 1 := by
  have b : 0 < 2 ^ t := j4 t
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun k a ↦ bJ (by omega))
    (by rcases bI (t := t) (k := 2 ^ t - 1) (by omega) with h | h <;> simp [h])
lemma es (t : ℕ) : (fM t).natDegree = 2 ^ t - 1 := by
  have b : 0 < 2 ^ t := j4 t
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun k a ↦ bN (by omega))
    (by rcases bM (t := t) (k := 2 ^ t - 1) (by omega) with h | h <;> simp [h])
def fs (p : Polynomial ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ range m, Polynomial.C (p.coeff k) * Polynomial.X ^ k

lemma bH (p : Polynomial ℂ) (m k : ℕ) :
    (fs p m).coeff k = if k < m then p.coeff k else 0 := by simp [fs, coeff_C_mul]

lemma bL {t k : ℕ} (a : k < 2 ^ t) : (fJ (t + 1)).coeff k = (fJ t).coeff k := by
  rw [fK, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
lemma bO {t k : ℕ} (a : k < 2 ^ t) : (fM (t + 1)).coeff k = (fJ t).coeff k := by
  rw [fN, coeff_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero]
lemma eE (t m : ℕ) {z : ℂ} (u : m ≤ 2 ^ t) (j : ‖z‖ = 1) :
    ‖(fs (fJ t) m).eval z‖ ≤ 5 * sqrt m ∧
      ‖(fs (fM t) m).eval z‖ ≤ 5 * sqrt m := by
  induction t generalizing m with
  | zero =>
    have : m ≤ 1 := by simpa using u
    interval_cases m <;> norm_num [fs]
  | succ t ih =>
    have l : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by simp [pow_succ, mul_two]
    by_cases hlow : m ≤ 2 ^ t
    · have f : fs (fJ (t + 1)) m = fs (fJ t) m := by
        ext k; simp only [bH]; split_ifs with hk; exact bL (hk.trans_le hlow); rfl
      have g : fs (fM (t + 1)) m = fs (fJ t) m := by
        ext k; simp only [bH]; split_ifs with hk; exact bO (hk.trans_le hlow); rfl
      rw [f, g]; exact ⟨(ih m hlow).1, (ih m hlow).1⟩
    · let r := m - 2 ^ t
      have a : 2 ^ t + r = m := by dsimp [r]; omega
      have n : r ≤ 2 ^ t := by dsimp [r]; omega
      have h : sqrt (2 ^ (t + 1) : ℝ) + 5 * sqrt r ≤ 5 * sqrt ((2 ^ t + r : ℕ) : ℝ) := by
        have b : (2 ^ (t + 1) : ℝ) = 2 * (2 ^ t : ℝ) := by rw [pow_succ]; ring
        have q : (r : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast n
        rw [b]; push_cast
        nlinarith [iJ (show 0 ≤ 2 * (2 ^ t : ℝ) by positivity), iJ (show 0 ≤ (r : ℝ) by positivity),
          iJ (show 0 ≤ (2 ^ t : ℝ) + r by positivity), iI (2 * (2 ^ t : ℝ)),
          iI (r : ℝ), iI ((2 ^ t : ℝ) + r),
          iO (sqrt (2 * (2 ^ t : ℝ)) - sqrt r),
          iO (sqrt (2 * (2 ^ t : ℝ)) + 5 * sqrt r - 5 * sqrt ((2 ^ t : ℝ) + r))]
      have d (s : ℂ) (p : ‖s‖ = 1) :
          ‖(fJ t).eval z + s * (z ^ (2 ^ t) * (fs (fM t) r).eval z)‖ ≤ 5 * sqrt m := by
        have c := norm_add_le ((fJ t).eval z) (s * (z ^ (2 ^ t) * (fs (fM t) r).eval z))
        rw [norm_mul, p, one_mul, norm_mul, norm_pow, j, one_pow, one_mul] at c
        rw [← a]; exact c.trans ((add_le_add (eF t j) (ih r n).2).trans h)
      have f : fs (fJ (t + 1)) (2 ^ t + r) =
          fJ t + Polynomial.X ^ (2 ^ t) * fs (fM t) r := by
        ext k; simp only [bH, coeff_add, coeff_X_pow_mul']
        by_cases c : k < 2 ^ t
        · rw [if_pos (by omega), if_neg (by omega), add_zero]; exact bL c
        · by_cases b : k < 2 ^ t + r
          · rw [if_pos b, if_pos (by omega), if_pos (by omega), bJ (t := t) (by omega), zero_add,
              fK, coeff_add, coeff_X_pow_mul', if_pos (by omega), bJ (t := t) (by omega), zero_add]
          · rw [if_neg b, if_pos (by omega), bJ (by omega), zero_add, if_neg (by omega)]
      have g : fs (fM (t + 1)) (2 ^ t + r) =
          fJ t - Polynomial.X ^ (2 ^ t) * fs (fM t) r := by
        ext k; simp only [bH, coeff_sub, coeff_X_pow_mul']
        by_cases c : k < 2 ^ t
        · rw [if_pos (by omega), if_neg (by omega), sub_zero]; exact bO c
        · by_cases b : k < 2 ^ t + r
          · rw [if_pos b, if_pos (by omega), if_pos (by omega), bJ (by omega), zero_sub,
              fN, coeff_sub, coeff_X_pow_mul', if_pos (by omega), bJ (by omega), zero_sub]
          · rw [if_neg b, if_pos (by omega), bJ (by omega), zero_sub, if_neg (by omega), neg_zero]
      constructor
      · rw [← a, f]; simpa [eval_add, eval_mul, eval_pow, eval_X, a] using d 1 (by simp)
      · rw [← a, g]; simpa [eval_sub, eval_mul, eval_pow, eval_X, sub_eq_add_neg, a] using d (-1) (by simp)
end

section
open scoped ComplexConjugate

def cH (t : ℕ) : ℕ := 2 ^ (t + 10)
def dm (t : ℕ) : ℕ := 2 ^ (t + 11) + 2 ^ t - 1

structure au (n t : ℕ) (γ : ℝ) : Prop where
  ik : Odd t
  i3 : 0 < γ
  i1 : γ ≤ 1 / 2 ^ 40
  hX : γ * n = dm t

def cs (t : ℕ) : Finset ℕ :=
  (range (2 ^ t)).image (fun j => cH t + j) ∪ (range (2 ^ t)).image (fun j => 2 * cH t + j)
def cG (n t : ℕ) : Finset ℕ := (Finset.Icc 1 n) \ cs t

def bY (t : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ cH t * fJ t + Polynomial.X ^ (2 * cH t) * fM t
def c7 (t : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ cH t * fJ t + Polynomial.X ^ (2 * cH t) * fJ t
def cF (n t u : ℕ) : Polynomial ℂ :=
  fs (fJ u) (n + 1) - c7 t
def cx (t : ℕ) (θ : ℝ) : ℝ := ((bY t).eval (gU (2 * θ))).re
def evenSine (n t u : ℕ) (θ : ℝ) : ℝ := ((cF n t u).eval (gU (2 * θ))).im

lemma cI (t : ℕ) : cH t = 2 ^ t * 2 ^ 10 := by simp [cH, pow_add]
lemma gP (t : ℕ) : 2 * cH t = 2 ^ (t + 11) := by simp [cH, pow_succ']

lemma au.iq {n t : ℕ} {γ : ℝ} (h : au n t γ) : 2 ^ (t + 11) ≤ n := by
  have a : (dm t : ℝ) ≤ n := by
    rw [← h.hX]; nlinarith [h.i1, (show (0 : ℝ) ≤ n by positivity)]
  have b : dm t ≤ n := by exact_mod_cast a
  have := j4 t; rw [dm] at b; omega
lemma au.ir {n t : ℕ} {γ : ℝ} (h : au n t γ) : 2 * cH t + 2 ^ t ≤ n + 1 := by
  have a : (dm t : ℝ) ≤ n := by
    rw [← h.hX]; nlinarith [h.i1, (show (0 : ℝ) ≤ n by positivity)]
  have b : dm t ≤ n := by exact_mod_cast a
  have := j4 (t + 11); rw [gP]; rw [dm] at b; omega
@[simp] lemma eh (t k : ℕ) :
    k ∈ cs t ↔ (∃ j < 2 ^ t, k = cH t + j) ∨ ∃ j < 2 ^ t, k = 2 * cH t + j := by simp [cs, eq_comm]
@[simp] lemma ei (n t k : ℕ) : k ∈ cG n t ↔ 1 ≤ k ∧ k ≤ n ∧ k ∉ cs t := by simp [cG, and_assoc]

lemma ct {n t : ℕ} (a : 2 * cH t + 2 ^ t ≤ n + 1) : cs t ⊆ range (n + 1) := by
  intro k b; simp only [eh, j5] at b ⊢
  have : 2 ^ t ≤ cH t := by rw [cI]; have := j4 t; omega
  rcases b with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega
lemma bP (t : ℕ) (p q : Polynomial ℂ) (a : ∀ k, 2 ^ t ≤ k → p.coeff k = 0) (f : ∀ k, 2 ^ t ≤ k → q.coeff k = 0) :
    (∀ j < 2 ^ t, (Polynomial.X ^ cH t * p + Polynomial.X ^ (2 * cH t) * q).coeff (cH t + j) = p.coeff j) ∧
    (∀ j < 2 ^ t, (Polynomial.X ^ cH t * p + Polynomial.X ^ (2 * cH t) * q).coeff (2 * cH t + j) = q.coeff j) ∧
    (∀ k, k ∉ cs t → (Polynomial.X ^ cH t * p + Polynomial.X ^ (2 * cH t) * q).coeff k = 0) := by
  have d : 2 ^ t ≤ cH t := by rw [cI]; have := j4 t; omega
  refine ⟨fun j c ↦ ?_, fun j c ↦ ?_, fun k b ↦ ?_⟩
  · rw [coeff_add, coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega), if_neg (by omega)]; simp
  · rw [coeff_add, coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega), if_pos (by omega),
      show 2 * cH t + j - cH t = cH t + j by omega, a _ (by omega)]; simp
  · rw [coeff_add, coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · rw [a _ (by omega), f _ (by by_contra h; exact b ((eh t k).2 (Or.inr ⟨k - 2 * cH t, by omega, by omega⟩))), zero_add]
    · rw [a _ (by by_contra h; exact b ((eh t k).2 (Or.inl ⟨k - cH t, by omega, by omega⟩))), add_zero]
    · omega
    · simp
lemma bC (t j : ℕ) (a : j < 2 ^ t) : (bY t).coeff (cH t + j) = (fJ t).coeff j :=
  (bP t _ _ (fun _ ↦ bJ) (fun _ ↦ bN)).1 j a
lemma bD (t j : ℕ) (a : j < 2 ^ t) : (bY t).coeff (2 * cH t + j) = (fM t).coeff j :=
  (bP t _ _ (fun _ ↦ bJ) (fun _ ↦ bN)).2.1 j a
lemma gC (t : ℕ) : (bY t).support = cs t := by
  ext k; simp only [mem_support_iff, ne_eq, eh]
  refine ⟨fun a ↦ by_contra fun b ↦ a ((bP t _ _ (fun _ ↦ bJ)
      (fun _ ↦ bN)).2.2 k (by rwa [eh])), fun a ↦ ?_⟩
  rcases a with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [bC t j hj]; rcases bI hj with h | h <;> simp [h]
  · rw [bD t j hj]; rcases bM hj with h | h <;> simp [h]
lemma bE (t k : ℕ) (a : k ∉ cs t) : (c7 t).coeff k = 0 :=
  (bP t _ _ (fun _ ↦ bJ) (fun _ ↦ bJ)).2.2 k a
lemma bK {a b k : ℕ} (c : a ≤ b) (d : k < 2 ^ a) :
    (fJ b).coeff k = (fJ a).coeff k := by
  induction b, c using Nat.le_induction with
  | base => rfl
  | succ b c ih => rw [bL (d.trans_le (pow_le_pow_right (by norm_num) c)), ih]
lemma bG {n t u k : ℕ} (a : n + 1 ≤ 2 ^ u) (b : k ∈ cG n t) :
    (cF n t u).coeff k = 1 ∨ (cF n t u).coeff k = -1 := by
  rw [ei] at b
  rw [cF, coeff_sub, bH, if_pos (by omega), bE t k b.2.2, sub_zero]
  exact bI (by omega)
lemma bF {n t u k : ℕ} (r : t + 12 ≤ u) (c : 2 * cH t + 2 ^ t ≤ n + 1) (l : k ∈ cs t) :
    (cF n t u).coeff k = 0 := by
  have h := Finset.mem_range.mp (ct c l)
  rw [cF, coeff_sub, bH, if_pos h, c7]
  have p (d j : ℕ) (f : j < 2 ^ t) : (fM (t + d + 1)).coeff j = (fJ t).coeff j := by
    rw [bO (f.trans_le (pow_le_pow_right (by norm_num) (by omega)))]
    exact bK (by omega) f
  have b (m j : ℕ) : (fJ (m + 1)).coeff (2 ^ m + j) = (fM m).coeff j := by
    rw [fK, coeff_add, coeff_X_pow_mul', if_pos (by omega), bJ (by omega)]; simp
  have g := bP t _ _ (fun _ ↦ bJ) (fun _ ↦ bJ)
  have q : 2 ^ t ≤ cH t := by rw [cI]; have := j4 t; omega
  rcases (eh t k).mp l with ⟨j, f, rfl⟩ | ⟨j, f, rfl⟩
  · rw [g.1 j f, bK (a := t + 11) (by omega) (by rw [← gP]; omega),
      show cH t + j = 2 ^ (t + 10) + j from rfl, b, p 9 j f, sub_self]
  · rw [g.2.1 j f, bK (a := t + 12) r (by rw [show 2 ^ (t + 12) = 2 * cH t + 2 * cH t by simp [cH, pow_add]; ring]; omega),
      show 2 * cH t + j = 2 ^ (t + 11) + j by rw [gP], b, p 10 j f, sub_self]
lemma cy (t : ℕ) (θ : ℝ) :
    cx t θ = ((gU (2 * θ)) ^ cH t * (fJ t).eval (gU (2 * θ)) +
      (gU (2 * θ)) ^ (2 * cH t) * (fM t).eval (gU (2 * θ))).re := by simp [cx, bY]

lemma aU {n t : ℕ} {γ : ℝ} (h : au n t γ) (θ : ℝ) :
    |cx t θ| ≤ sqrt n := by
  let z := gU (2 * θ); have a : ‖z‖ = 1 := eN _
  rw [cy]
  have c := (abs_re_le_norm _).trans (norm_add_le (z ^ cH t * (fJ t).eval z) (z ^ (2 * cH t) * (fM t).eval z))
  simp only [norm_mul, norm_pow, a, one_pow, one_mul] at c
  have b : (2 ^ (t + 3) : ℝ) ≤ n := by exact_mod_cast (pow_le_pow_right (by norm_num) (by omega)).trans h.iq
  have d : 2 * sqrt (2 ^ (t + 1) : ℝ) ≤ sqrt n := by
    have f : (2 ^ (t + 3) : ℝ) = 4 * (2 ^ (t + 1) : ℝ) := by rw [show t + 3 = (t + 1) + 2 by omega, pow_add]; ring
    nlinarith [iJ (show 0 ≤ (2 ^ (t + 1) : ℝ) by positivity), iJ (show 0 ≤ (n : ℝ) by positivity),
      iI (2 ^ (t + 1) : ℝ), iI (n : ℝ)]
  linarith [eF t a, eG t a]
lemma aV {n t u : ℕ} {γ : ℝ} (h : au n t γ)
    (a : n + 1 ≤ 2 ^ u) (θ : ℝ) : |evenSine n t u θ| ≤ 6 * sqrt n := by
  let z := gU (2 * θ); have d : ‖z‖ = 1 := eN _
  have m : (5 : ℝ) ≤ n := by
    have : 2 ^ 11 ≤ n := (pow_le_pow_right (by norm_num) (by omega)).trans h.iq
    exact_mod_cast (by omega : 5 ≤ n)
  have k : (2 ^ (t + 5) : ℝ) ≤ n := by exact_mod_cast (pow_le_pow_right (by norm_num) (by omega)).trans h.iq
  have f : sqrt ((n + 1 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * sqrt n := by
    have j := iJ (show 0 ≤ ((n + 1 : ℕ) : ℝ) by positivity)
    have c : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    nlinarith [iJ (show 0 ≤ (n : ℝ) by positivity), iI (n : ℝ), iI ((n + 1 : ℕ) : ℝ)]
  have g : 2 * sqrt (2 ^ (t + 1) : ℝ) ≤ (1 / 2 : ℝ) * sqrt n := by
    have p : (2 ^ (t + 5) : ℝ) = 16 * (2 ^ (t + 1) : ℝ) := by rw [show t + 5 = (t + 1) + 4 by omega, pow_add]; ring
    nlinarith [iJ (show 0 ≤ (2 ^ (t + 1) : ℝ) by positivity), iJ (show 0 ≤ (n : ℝ) by positivity),
      iI (2 ^ (t + 1) : ℝ), iI (n : ℝ)]
  have b : evenSine n t u θ = ((fs (fJ u) (n + 1)).eval z -
      z ^ cH t * (fJ t).eval z - z ^ (2 * cH t) * (fJ t).eval z).im := by
    simp [evenSine, cF, c7, z]; ring
  rw [b]
  have j := norm_sub_le ((fs (fJ u) (n + 1)).eval z - z ^ cH t * (fJ t).eval z)
      (z ^ (2 * cH t) * (fJ t).eval z)
  have l := norm_sub_le ((fs (fJ u) (n + 1)).eval z) (z ^ cH t * (fJ t).eval z)
  simp only [norm_mul, norm_pow, d, one_pow, one_mul] at j l
  linarith [abs_im_le_norm ((fs (fJ u) (n + 1)).eval z -
      z ^ cH t * (fJ t).eval z - z ^ (2 * cH t) * (fJ t).eval z),
    (eE u (n + 1) a d).1, eF t d]
end

section
namespace aa

lemma dI (k : ℕ) (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3)
    (f : ℝ → ℝ) (y : Fin (k + 1) → ℝ) (x b : ℝ)
    (hf : ContDiff ℝ (k + 1) f) (hy : StrictMono y)
    (q0 : 0 < b) (q3 : b < (1 : ℝ) / 2048)
    (q7 : ∀ i j, i ≠ j → b ≤ |y i - y j|) (q4 : ∀ i, |y i - x| ≤ 7 * b)
    (hvalue : ∀ i, |f (y i)| ≤ b ^ 3 / 128) (v : ∀ t, |iteratedDeriv (k + 1) f t| ≤ 18) :
    |iteratedDeriv k f x| < 1 / 4 := by
  classical
  have r : ∀ (m : ℕ) (g : ℝ → ℝ) (u : Fin (m + 1) → ℝ),
      ContDiff ℝ m g → StrictMono u → (∀ i, g (u i) = 0) →
      ∃ z ∈ Set.Icc (u 0) (u (Fin.last m)), iteratedDeriv m g z = 0 := by
    intro m; induction m with
    | zero => intro g u _ _ hz; exact ⟨u 0, ⟨le_rfl, by simp⟩, by simpa using hz 0⟩
    | succ m ih =>
      intro g u hg hu hz
      have hr (i : Fin (m + 1)) : ∃ c ∈ Set.Ioo (u i.castSucc) (u i.succ), deriv g c = 0 :=
        exists_deriv_eq_zero (hu Fin.castSucc_lt_succ) hg.continuous.continuousOn (by rw [hz, hz])
      let c : Fin (m + 1) → ℝ := fun i ↦ choose (hr i)
      have hc (i : Fin (m + 1)) := choose_spec (hr i)
      obtain ⟨z, q8, l⟩ := ih (deriv g) c hg.deriv'
        (fun i j qj ↦ (hc i).1.2.trans ((hu.monotone (Fin.mk_le_mk.mpr (by omega : i.1 + 1 ≤ j.1))).trans_lt (hc j).1.1))
        (fun i ↦ (hc i).2)
      exact ⟨z, ⟨(hc 0).1.1.le.trans q8.1, q8.2.trans (hc (Fin.last m)).1.2.le⟩, by simpa only [iteratedDeriv_succ'] using l⟩
  have h : ∀ (m : ℕ) (P : Polynomial ℝ) (t : ℝ), iteratedDeriv m (fun s ↦ P.eval s) t = ((derivative^[m]) P).eval t := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      intro P t; rw [iteratedDeriv_succ', show deriv (fun s ↦ P.eval s) = fun s ↦ P.derivative.eval s from funext fun s ↦ P.deriv,
        ih, iterate_succ_apply']
      exact congrArg (Polynomial.eval t) ((Function.Commute.self_iterate (derivative : Polynomial ℝ → Polynomial ℝ) m) P).symm
  let P : Polynomial ℝ := Lagrange.interpolate univ y (fun i ↦ f (y i))
  have hP : ContDiff ℝ (k + 1) (fun t ↦ P.eval t) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a => simp only [eval_monomial]; fun_prop
  obtain ⟨z, hz, l⟩ := r k (fun t ↦ f t - P.eval t) y ((hf.of_le (by norm_num)).sub (hP.of_le (by norm_num))) hy
    (fun i ↦ by dsimp only [P]; rw [Lagrange.eval_interpolate_at_node _ hy.injective.injOn (Finset.mem_univ i), sub_self])
  let w (j : Fin (k + 1)) : ℝ := (k.factorial : ℝ) / ∏ i ∈ Finset.univ.erase j, (y j - y i)
  have q6 : iteratedDeriv k f z = ∑ i, w i * f (y i) := by
    change iteratedDeriv k (f - fun t ↦ P.eval t) z = 0 at l
    rw [iteratedDeriv_sub ((hf.of_le (by norm_num)).contDiffAt) ((hP.of_le (by norm_num)).contDiffAt),
      h, Lagrange.iterate_derivative_interpolate (fun i ↦ f (y i)) hy.injective.injOn (by simp)] at l
    simp [w, mul_sum, div_eq_mul_inv, mul_comm, eval_finsetSum, mul_left_comm] at l ⊢
    linarith
  have q9 : |iteratedDeriv k f x - ∑ i, w i * f (y i)| ≤ 126 * b := by
    rw [← q6]
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := iteratedDeriv k f) (x := z) (y := x)
      (fun t _ ↦ (hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt)
      (fun t _ ↦ by rw [← iteratedDeriv_succ]; simpa only [iZ] using v t) convex_univ (Set.mem_univ z) (Set.mem_univ x)
    simp only [iZ] at hm
    have ql : |x - z| ≤ 7 * b := by
      rw [iS, abs_le]; exact ⟨by linarith [(abs_le.mp (q4 0)).1, hz.1], by linarith [(abs_le.mp (q4 (Fin.last k))).2, hz.2]⟩
    nlinarith
  have qh : |∑ i, w i * f (y i)| ≤ (k + 1 : ℝ) * ((k.factorial : ℝ) / b ^ k * (b ^ 3 / 128)) := by
    refine (iY _ _).trans ((sum_le_sum (g := fun _ ↦ (k.factorial : ℝ) / b ^ k * (b ^ 3 / 128)) fun j _ ↦ ?_).trans (by simp [nsmul_eq_mul]))
    rw [iT]
    have q2 : b ^ k ≤ |∏ i ∈ Finset.univ.erase j, (y j - y i)| := by
      rw [Finset.abs_prod, show b ^ k = ∏ _i ∈ Finset.univ.erase j, b by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]]
      exact Finset.prod_le_prod (fun _ _ ↦ q0.le) fun i hi ↦ by
        simpa only [iS] using q7 i j (Finset.ne_of_mem_erase hi)
    have hw : |w j| ≤ (k.factorial : ℝ) / b ^ k := by
      rw [show w j = (k.factorial : ℝ) / ∏ i ∈ Finset.univ.erase j, (y j - y i) from rfl, abs_div, iF (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) q2
    exact mul_le_mul hw (hvalue j) (iP _) (by positivity)
  have qf : |iteratedDeriv k f x| ≤ |iteratedDeriv k f x - ∑ i, w i * f (y i)| + |∑ i, w i * f (y i)| := by
    simpa [sub_add_cancel] using iR (iteratedDeriv k f x - ∑ i, w i * f (y i)) (∑ i, w i * f (y i))
  have d : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → (m + 1 : ℝ) * ((m.factorial : ℝ) / b ^ m * (b ^ 3 / 128)) ≤ 3 / 16 :=
    fun m h1 h3 ↦ by interval_cases m <;> norm_num <;> field_simp [q0.ne'] <;> nlinarith [iO b]
  linarith [d k hk₁ hk₃]
end aa
end

section

namespace ab

open Set

def dr (n k : ℕ) : ℝ := (k : ℝ) * π / n

def dq (n k : ℕ) : Set ℝ :=
  Icc (dr n k) (dr n (k + 1))

def dN (b a : ℕ) : Finset ℕ :=
  (range a).image (b + ·)
@[simp] lemma el {a b i : ℕ} :
    i ∈ dN a b ↔ a ≤ i ∧ i < a + b := by
  constructor
  · simp only [dN, Finset.mem_image, j5]
    rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hsi, hi⟩
    simp only [dN, Finset.mem_image, j5]
    exact ⟨i - a, by omega, by omega⟩
@[simp] lemma bs (b a : ℕ) :
    (dN b a).card = a := by
  rw [dN, Finset.card_image_of_injective]
  · simp
  · exact fun _ _ h ↦ Nat.add_left_cancel h
lemma dw (n : ℕ) : dr n 0 = 0 := by
  simp [dr]

lemma ds (n k l : ℕ) :
    dr n (k + l) = dr n k + dr n l := by
  simp only [dr, Nat.cast_add]
  ring

lemma dv (n k : ℕ) :
    dr n (k + 1) = dr n k + π / n := by
  rw [ds]
  simp [dr]

lemma du {n : ℕ} (a : 0 < n) :
    StrictMono (dr n) := by
  intro i j b
  simp only [dr]
  have a' : (0 : ℝ) < n := by exact_mod_cast a
  have c : 0 < π / (n : ℝ) := iM j1 a'
  simpa [mul_div_assoc] using (mul_lt_mul_of_pos_right (by exact_mod_cast b) c)
lemma dt {n : ℕ} (a : 0 < n) :
    Monotone (dr n) := (du a).monotone
def eB (I : ℝ × ℝ) : ℝ × ℝ := (-I.2, -I.1)

def fq (I : ℝ × ℝ) : ℝ × ℝ :=
  (π - I.2, π - I.1)

def fr (I : ℝ × ℝ) : ℝ × ℝ :=
  (π + I.1, π + I.2)

@[simp] lemma ec {a b x : ℝ} :
    x ∈ Icc a b ↔ -x ∈ Icc (eB (a, b)).1 (eB (a, b)).2 := by
  change (a ≤ x ∧ x ≤ b) ↔ (-b ≤ -x ∧ -x ≤ -a)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

@[simp] lemma ed {a b x : ℝ} :
    x ∈ Icc a b ↔
      π - x ∈ Icc (fq (a, b)).1 (fq (a, b)).2 := by
  change (a ≤ x ∧ x ≤ b) ↔
    (π - b ≤ π - x ∧ π - x ≤ π - a)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

@[simp] lemma ee {a b x : ℝ} :
    x ∈ Icc a b ↔
      π + x ∈ Icc (fr (a, b)).1 (fr (a, b)).2 := by
  simp [fr]

def bB (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] : Finset ℕ :=
  (range N).filter fun i ↦ i + 1 < N ∧ ¬ (bad i ↔ bad (i + 1))

def fU (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] : Finset ℕ :=
  (range N).filter fun i ↦ bad i ∧ (i = 0 ∨ ¬ bad (i - 1))

@[simp] lemma ef {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] :
    i ∈ bB N bad ↔ i + 1 < N ∧ ¬ (bad i ↔ bad (i + 1)) := by
  simp [bB]
  omega

@[simp] lemma en {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] :
    i ∈ fU N bad ↔
      i < N ∧ bad i ∧ (i = 0 ∨ ¬ bad (i - 1)) := by
  simp [fU]

def aK (N : ℕ) (bad : ℕ → Prop) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < N ∧
    (∀ i ∈ range N, a ≤ i → i ≤ b → bad i) ∧
    (a = 0 ∨ ¬ bad (a - 1)) ∧
    (b + 1 = N ∨ ¬ bad (b + 1))

instance instDecidableIsMaximalBadRun (N : ℕ) (bad : ℕ → Prop)
    [DecidablePred bad] (a b : ℕ) : Decidable (aK N bad a b) := by
  unfold aK
  infer_instance

def ea (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] :
    Finset (ℕ × ℕ) :=
  ((range N).product (range N)).filter fun I ↦
    aK N bad I.1 I.2

lemma aK.iu {N a b c d : ℕ} {bad : ℕ → Prop}
    (h₁ : aK N bad a b) (h₂ : aK N bad c d)
    (l : a = c) : (a, b) = (c, d) := by
  subst c
  congr 1
  apply le_antisymm
  · by_contra hnot
    have g : d < b := Nat.lt_of_not_ge hnot
    have f : bad (d + 1) :=
      h₁.2.2.1 (d + 1) (Finset.mem_range.2 (iH g h₁.2.1))
        (le_succ_of_le h₂.1) g
    rcases h₂.2.2.2.2 with heq | hnbad
    · have k : N ≤ b := by omega
      exact (Nat.not_le_of_gt h₁.2.1) k
    · exact hnbad f
  · by_contra hnot
    have h : b < d := Nat.lt_of_not_ge hnot
    have f : bad (b + 1) :=
      h₂.2.2.1 (b + 1) (Finset.mem_range.2 (iH h h₂.2.1))
        (le_succ_of_le h₁.1) h
    rcases h₁.2.2.2.2 with heq | hnbad
    · have j : N ≤ d := by omega
      exact (Nat.not_le_of_gt h₂.2.1) j
    · exact hnbad f
@[simp] lemma em {N a b : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] :
    (a, b) ∈ ea N bad ↔ aK N bad a b := by
  constructor
  · intro h
    exact (j7.mp h).2
  · intro h
    apply j7.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (h.1.trans_lt h.2.1), Finset.mem_range.mpr h.2.1⟩, h⟩

lemma d0 {N i : ℕ} {bad : ℕ → Prop} [DecidablePred bad]
    (d : i < N) (hi : bad i) :
    ∃ a, a ≤ i ∧ a ∈ fU N bad ∧
      ∀ j, a ≤ j → j ≤ i → bad j := by
  induction i with
  | zero =>
      refine ⟨0, le_rfl, ?_, ?_⟩
      · rw [en]
        exact ⟨d, hi, Or.inl rfl⟩
      · intro j hj₀ hj₁
        have : j = 0 := by omega
        simpa [this] using hi
  | succ i ih =>
      by_cases hprev : bad i
      · obtain ⟨a, g, b, c⟩ := ih (by omega) hprev
        refine ⟨a, by omega, b, ?_⟩
        intro j f h
        by_cases hj : j = i + 1
        · simpa [hj] using hi
        · exact c j f (by omega)
      · refine ⟨i + 1, le_rfl, ?_, ?_⟩
        · rw [en]
          refine ⟨d, hi, Or.inr ?_⟩
          change ¬ bad i
          exact hprev
        · intro j hj₀ hj₁
          have : j = i + 1 := by omega
          simpa [this] using hi
lemma cV {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] (s : i < N) (hi : bad i) :
    ∃ a b, aK N bad a b ∧ a ≤ i ∧ i ≤ b := by
  obtain ⟨a, w, f, m⟩ := d0 s hi
  let P : ℕ → Prop := fun b ↦
    b < N ∧ ∀ j ∈ range N, a ≤ j → j ≤ b → bad j
  let _ : DecidablePred P := fun _ ↦ inferInstance
  have c : i ≤ N - 1 := by omega
  have t : P i := by
    refine ⟨s, ?_⟩
    intro j u q x
    exact m j q x
  let b := Nat.findGreatest P (N - 1)
  have r : i ≤ b := by
    exact Nat.le_findGreatest c t
  have p : P b := by
    exact Nat.findGreatest_spec c t
  have g : b + 1 = N ∨ ¬ bad (b + 1) := by
    by_cases heq : b + 1 = N
    · exact Or.inl heq
    · right
      intro v
      have l : b + 1 < N := by omega
      have d : b + 1 ≤ N - 1 := by omega
      have h : P (b + 1) := by
        refine ⟨l, ?_⟩
        intro j u q y
        by_cases hj : j = b + 1
        · simpa [hj] using v
        · exact p.2 j u q (by omega)
      exact (Nat.findGreatest_is_greatest (P := P) (n := N - 1)
        (k := b + 1) (Nat.lt_succ_self b) d) h
  refine ⟨a, b, ?_, w, r⟩
  refine ⟨w.trans r, p.1, p.2, ?_, g⟩
  exact (en.mp f).2.2
lemma cW {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] (f : i < N) (hi : bad i) :
    ∃ I ∈ ea N bad, I.1 ≤ i ∧ i ≤ I.2 := by
  obtain ⟨a, b, g, c, d⟩ := cV f hi
  exact ⟨(a, b), em.mpr g, c, d⟩
lemma cU {f : ℝ → ℝ} (d : Continuous f)
    {x y a : ℝ} (c : x ≤ y)
    (b : (f x < a ∧ a ≤ f y) ∨
      (f y < a ∧ a ≤ f x)) :
    ∃ u ∈ Icc x y, f u = a := by
  rcases b with h | h
  · rcases intermediate_value_Icc c d.continuousOn ⟨h.1.le, h.2⟩ with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rcases intermediate_value_Icc' c d.continuousOn ⟨h.1.le, h.2⟩ with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
lemma cP {f : ℝ → ℝ} (d : Continuous f)
    {x y a : ℝ} (c : x ≤ y)
    (b : (|f x| < a ∧ a ≤ |f y|) ∨
      (|f y| < a ∧ a ≤ |f x|)) :
    ∃ u ∈ Icc x y, |f u| = a :=
  cU d.abs c b
end ab

end

open ab


section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace a9

def fz : Measure ℝ :=
  bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩

instance instIsProbabilityMeasureRademacher :
    IsProbabilityMeasure fz := by
  unfold fz
  infer_instance

lemma dP :
    ∫ x, x ∂fz = 0 := by
  rw [fz, integral_bernoulliMeasure]
  norm_num

lemma b8 :
    ∀ᵐ x ∂fz, x ∈ Icc (-1 : ℝ) 1 := by
  rw [fz, bernoulliMeasure_def]
  simp only [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff measurableSet_Icc).2 (by norm_num)
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff measurableSet_Icc).2 (by norm_num)

lemma dF :
    HasSubgaussianMGF id 1 fz := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := fz) (X := id) measurable_id.aemeasurable
    b8 dP
  have a : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2) = (1 : ℝ≥0) := by
    norm_num
  rw [a] at h
  exact h
lemma b6 :
    ∀ᵐ x ∂fz, |x| = 1 := by
  have a : MeasurableSet {x : ℝ | |x| = 1} :=
    measurable_abs (measurableSet_singleton 1)
  rw [fz, bernoulliMeasure_def]
  simp only [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff a).2 (by norm_num)
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff a).2 (by norm_num)
def fy (a : Type*) [Fintype a] :
    Measure (a → ℝ) :=
  Measure.pi fun _ : a ↦ fz
instance instIsProbabilityMeasureRademacherProduct
    (iota : Type*) [Fintype iota] :
    IsProbabilityMeasure (fy iota) := by
  unfold fy
  infer_instance

lemma dJ
    (a : Type*) [Fintype a] :
    iIndepFun (fun i : a ↦ fun ω : a → ℝ ↦ ω i)
      (fy a) := by
  unfold fy
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
lemma b7
    (a : Type*) [Fintype a] :
    ∀ᵐ ω ∂fy a, ∀ i, |ω i| = 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (μ := fun _ : a ↦ fz) i)
    |>.quasiMeasurePreserving.tendsto_ae b6
lemma dG
    (a : Type*) [Fintype a] (i : a) :
    HasSubgaussianMGF (fun ω : a → ℝ ↦ ω i) 1
      (fy a) := by
  refine HasSubgaussianMGF.of_map (μ := fy a) (X := id)
    (Y := fun ω : a → ℝ ↦ ω i)
    (measurable_pi_apply i).aemeasurable ?_
  have b : (fy a).map (fun ω : a → ℝ ↦ ω i) =
      fz := by
    unfold fy
    exact (measurePreserving_eval (μ := fun _ : a ↦ fz) i).map_eq
  rw [b]
  exact dF
lemma dK
    (b : Type*) [Fintype b] (a : b → ℝ) :
    iIndepFun (fun i : b ↦ fun ω : b → ℝ ↦ a i * ω i)
      (fy b) := by
  have h := (dJ b).comp
    (fun i x ↦ a i * x) (fun i ↦ measurable_const.mul measurable_id)
  simpa [Function.comp_def] using h
lemma dH
    (b : Type*) [Fintype b] (a : b → ℝ) :
    HasSubgaussianMGF
      (fun ω : b → ℝ ↦ ∑ i, a i * ω i)
      (∑ i, ⟨a i ^ 2, iO (a i)⟩)
      (fy b) := by
  apply HasSubgaussianMGF.sum_of_iIndepFun
    (dK b a) (s := univ)
  intro i hi
  have h := (dG b i).const_mul (a i)
  have c : (⟨a i ^ 2, iO (a i)⟩ : ℝ≥0) * 1 =
      ⟨a i ^ 2, iO (a i)⟩ := mul_one _
  exact c ▸ h
def fo {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, Y i ω

@[simp]
lemma fp {Ω : Type*} (Y : ℕ → Ω → ℝ) :
    fo Y 0 = 0 := by
  funext ω
  simp [fo]

end a9

end

open a9



section

namespace aj


section

variable {I K : Type*} [Fintype I]

abbrev aT (I : Type*) [Fintype I] := EuclideanSpace ℝ I

def bQ (w : K → aT I) : Submodule ℝ (aT I) :=
  Submodule.span ℝ (Set.range w)

def dM (w : K → aT I) : Submodule ℝ (aT I) :=
  (bQ w)ᗮ

lemma eO (w : K → aT I) (k : K) :
    w k ∈ bQ w :=
  Submodule.subset_span (Set.mem_range_self k)

lemma ek (w : K → aT I) (x : aT I) :
    x ∈ dM w ↔ ∀ k, inner ℝ (w k) x = 0 := by
  constructor
  · intro c k
    exact (Submodule.mem_orthogonal (bQ w) x).1 c
      (w k) (eO w k)
  · intro c
    rw [dM, Submodule.mem_orthogonal]
    intro y b
    induction b using Submodule.span_induction with
    | mem y b =>
        obtain ⟨k, rfl⟩ := b
        exact c k
    | zero => simp
    | add y z _ _ b hz => rw [inner_add_left, b, hz, add_zero]
    | smul a y _ b => rw [inner_smul_left, b, mul_zero]
variable [Fintype K]

lemma d7 (w : K → aT I) :
    Module.finrank ℝ (bQ w) ≤ Fintype.card K :=
  finrank_range_le_card w

lemma d6 {K : Type*} (w : K → aT I) :
    Module.finrank ℝ (bQ w) +
      Module.finrank ℝ (dM w) = Fintype.card I := by
  calc
    Module.finrank ℝ (bQ w) +
        Module.finrank ℝ (dM w) =
        Module.finrank ℝ (aT I) := by
      exact Submodule.finrank_add_finrank_orthogonal (bQ w)
    _ = Fintype.card I := finrank_euclideanSpace

lemma bz (w : K → aT I) :
    Fintype.card I - Fintype.card K ≤
      Module.finrank ℝ (dM w) := by
  have a := d7 w
  have b := d6 w
  omega
variable {J : Type*} [DecidableEq I]

def bV (i : I) : aT I :=
  EuclideanSpace.single i 1

@[simp]
lemma dO (i : I) (x : aT I) :
    inner ℝ (bV i) x = x i := by
  rw [bV, EuclideanSpace.inner_single_left]
  norm_num

def gM (v : J → aT I) (b : Finset I)
    (a : Finset J) :
    Sum b a → aT I
  | Sum.inl i => bV i.1
  | Sum.inr j => v j.1
def gL (v : J → aT I) (b : Finset I)
    (a : Finset J) : Submodule ℝ (aT I) :=
  dM (gM v b a)
lemma eo
    (v : J → aT I) (b : Finset I)
    (a : Finset J) (x : aT I) :
    x ∈ gL v b a ↔
      (∀ i ∈ b, x i = 0) ∧
      (∀ j ∈ a, inner ℝ (v j) x = 0) := by
  rw [gL, ek]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [gM, dO] using
        h (Sum.inl ⟨i, hi⟩)
    · intro j c
      simpa [gM] using h (Sum.inr ⟨j, c⟩)
  · rintro ⟨hcoord, hdisc⟩ k
    cases k with
    | inl i =>
        simpa [gM, dO] using hcoord i.1 i.2
    | inr j =>
        simpa [gM] using hdisc j.1 j.2
lemma bA
    (v : J → aT I) (b : Finset I)
    (a : Finset J) :
    Fintype.card I - (b.card + a.card) ≤
      Module.finrank ℝ (gL v b a) := by
  have h := bz
    (gM v b a)
  rw [card_sum, card_coe, card_coe] at h
  exact h
end

end aj

end

open aj


section
namespace a5

def cb {I : Type*} [Fintype I] (x v : I → ℝ) : ℝ := ∑ i, x i * v i
def aE {I : Type*} (x : I → ℝ) : Prop := ∀ i, |x i| ≤ 1
def aL {I : Type*} (x : I → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1
def e4 {I : Type*} [Fintype I] (v : I → ℝ) : ℝ := sqrt (∑ i, (v i) ^ 2)

lemma cc {I : Type*} [Fintype I] (x v : I → ℝ) (a : e4 v = 0) : cb x v = 0 := by
  have b : ∑ i, v i ^ 2 = 0 := by
    have := iJ (Finset.sum_nonneg (s := univ) fun i _ ↦ iO (v i)); rw [← e4, a] at this; linarith
  exact sum_eq_zero fun i _ ↦ by
    have hi : v i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ iO (v j)).mp b i (Finset.mem_univ i)
    rw [sq_eq_zero_iff.mp hi, mul_zero]
def di {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) : Finset I :=
  Finset.univ.filter fun i ↦ |x i| = 1

def aB {I J : Type*} [Fintype I] [DecidableEq I]
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) : Prop :=
  ∃ x : I → ℝ, aE x ∧ Fintype.card I ≤ 2 * (di x).card ∧
    ∀ j, |cb (x - x₀) (v j)| ≤ c j * e4 (v j)

def aP (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] : Prop :=
  ∀ (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ), aE x₀ → (∀ j, 0 ≤ c j) →
    (∑ j, exp (-(c j) ^ 2 / 16)) ≤ (Fintype.card I : ℝ) / 16 → aB v x₀ c

def az {I J : Type*} [Fintype I] (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) : Prop :=
  ∃ x : I → ℝ, aL x ∧ ∀ j, |cb (x - x₀) (v j)| ≤ (c j + 30) * sqrt (Fintype.card I) * ‖v j‖

universe uI uJ

lemma dD {I : Type uI} {J : Type uJ} [Fintype I] [Fintype J]
    (qb : ∀ (K : Type uI) [Fintype K] [DecidableEq K], aP K J)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) (hx₀ : aE x₀) (m : ∀ j, 0 ≤ c j)
    (a : (∑ j, exp (-(c j) ^ 2 / 196)) ≤ (Fintype.card I : ℝ) / 16) :
    az v x₀ c := by
  classical
  generalize hdcard : Fintype.card I = d at a ⊢
  induction d using Nat.strong_induction_on generalizing I c with
  | h d ih =>
    by_cases hds : d ≤ 900
    · let y : I → ℝ := fun i ↦ if 0 ≤ x₀ i then 1 else -1
      refine ⟨y, fun i ↦ by dsimp [y]; split_ifs <;> simp, fun j ↦ ?_⟩
      have q0 (i : I) : |y i - x₀ i| ≤ 1 := by
        have := abs_le.mp (hx₀ i); dsimp [y]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have qd : |cb (y - x₀) (v j)| ≤ (d : ℝ) * ‖v j‖ :=
        (iY _ _).trans ((sum_le_sum (g := fun _ ↦ ‖v j‖) fun i _ ↦ by
          rw [Pi.sub_apply, iT]
          exact (mul_le_mul (q0 i) (by simpa [iZ] using norm_le_pi_norm (v j) i) (iP _) zero_le_one).trans_eq (one_mul _)).trans (by simp [hdcard]))
      have hs : sqrt d ≤ 30 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact_mod_cast hds⟩
      have q7 : (d : ℝ) ≤ (c j + 30) * sqrt d := by
        nlinarith [iJ (Nat.cast_nonneg d : (0 : ℝ) ≤ d), iI d, m j]
      rw [hdcard]; exact qd.trans (iD q7 (iQ _))
    · have qm : 900 < d := by omega
      have n : ∑ j, exp (-((2 * c j / 7) ^ 2) / 16) ≤ (Fintype.card I : ℝ) / 16 := by
        rw [hdcard]; convert a using 2 with j; congr 1; ring
      obtain ⟨x, q5, qe, q3⟩ := qb I v x₀ (fun j ↦ 2 * c j / 7) hx₀ (fun j ↦ by linarith [m j]) n
      let F := di x; let q := d / 2
      have qf : Fᶜ.card ≤ q := by dsimp only [F, q]; rw [Finset.card_compl, hdcard]; rw [hdcard] at qe; omega
      let K := Sum ↥(Fᶜ : Finset I) (Fin (q - Fᶜ.card))
      have z : Fintype.card K = q := by rw [card_sum, card_coe, card_fin, Nat.add_sub_of_le qf]
      let b (f : I → ℝ) : K → ℝ := Sum.elim (fun i ↦ f i) (fun _ ↦ 0)
      let c' : J → ℝ := fun j ↦ sqrt (c j ^ 2 + 196 * log ((d : ℝ) / q))
      have k : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have r : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have u : (1 : ℝ) ≤ (d : ℝ) / q := (le_div_iff₀ k).mpr (by norm_num; exact_mod_cast (show q ≤ d by omega))
      have t (j : J) : c' j ^ 2 = c j ^ 2 + 196 * log ((d : ℝ) / q) := iJ (by have := log_nonneg u; positivity)
      have w' : ∑ j, exp (-(c' j) ^ 2 / 196) ≤ (q : ℝ) / 16 := by
        have p (j : J) : exp (-(c' j) ^ 2 / 196) = exp (-(c j) ^ 2 / 196) * ((q : ℝ) / d) := by
          rw [t j, show -(c j ^ 2 + 196 * log ((d : ℝ) / q)) / 196 = -(c j) ^ 2 / 196 - log ((d : ℝ) / q) by ring,
            Real.exp_sub, exp_log (iM r k)]; field_simp
        simp_rw [p, ← sum_mul]
        exact (iD a (by positivity)).trans_eq (by field_simp)
      obtain ⟨yK, qa, qc⟩ := ih q (by omega) (I := K) (fun j ↦ b (v j)) (b x) c'
        (fun i ↦ by cases i with | inl i => exact q5 i | inr _ => simp [b]) (fun _ ↦ iI _) z w'
      let y : I → ℝ := fun i ↦ if hi : i ∈ F then x i else yK (Sum.inl ⟨i, Finset.mem_compl.mpr hi⟩)
      refine ⟨y, fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp [y]; split_ifs with hi
        · exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (j7.mp hi).2
        · exact qa _
      · have q1 : e4 (v j) ≤ sqrt d * ‖v j‖ := by
          have q6 : ∑ i, v j i ^ 2 ≤ d * ‖v j‖ ^ 2 := by
            rw [← hdcard]
            exact (sum_le_sum (g := fun _ ↦ ‖v j‖ ^ 2) fun i _ ↦ by
              have qo : |v j i| ≤ ‖v j‖ := by simpa [iZ] using norm_le_pi_norm (v j) i
              nlinarith [sq_abs (v j i), iP (v j i), iQ (v j)]).trans (by simp)
          rw [e4, ← sqrt_sq (iQ (v j)), ← sqrt_mul (Nat.cast_nonneg d)]; exact sqrt_le_sqrt q6
        have hp : |cb (x - x₀) (v j)| ≤ (2 * c j / 7 * sqrt d) * ‖v j‖ :=
          (q3 j).trans ((iC q1 (by linarith [m j])).trans_eq (by ring))
        have q4 : ‖b (v j)‖ ≤ ‖v j‖ :=
          (pi_norm_le_iff_of_nonneg (iQ _)).mpr fun i ↦ by
            cases i with | inl i => exact norm_le_pi_norm (v j) i | inr _ => simp [b]
        have hr : |cb (yK - b x) (b (v j))| ≤ ((c' j + 30) * sqrt q) * ‖v j‖ := by
          have h1 := qc j; rw [z] at h1
          exact h1.trans (iC q4 (iK (by linarith [iI (c j ^ 2 + 196 * log ((d : ℝ) / q))]) (iI _)))
        have q8 : cb (y - x) (v j) = cb (yK - b x) (b (v j)) := by
          rw [cb, ← F.sum_add_sum_compl, Finset.sum_eq_zero fun i hi ↦ by simp [y, hi], zero_add, cb, Fintype.sum_sum_type]
          simp only [Pi.sub_apply, b, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, ← sum_attach (s := Fᶜ)]
          exact sum_congr rfl fun i _ ↦ by simp [y, Finset.mem_compl.mp i.2]
        have l : 2 * c j / 7 * sqrt d + (c' j + 30) * sqrt q ≤ (c j + 30) * sqrt d := by
          have q9 : (450 : ℝ) ≤ q := by exact_mod_cast (show 450 ≤ q by omega)
          have qk : (d : ℝ) ≤ 2 * q + 1 := by exact_mod_cast (show d ≤ 2 * q + 1 by omega)
          have ql : 2 * (q : ℝ) ≤ d := by exact_mod_cast (show 2 * q ≤ d by omega)
          have qi : log ((d : ℝ) / q) ≤ 36 / 49 := by
            have h1 : log ((d : ℝ) / q) ≤ log ((901 : ℝ) / 450) := Real.log_le_log (iM r k) ((iN k).mpr (by nlinarith))
            have h2 : log ((901 : ℝ) / 450) ≤ log 2 + 1 / 900 := by
              rw [show (901 : ℝ) / 450 = 2 * (901 / 900) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 901 / 900 by norm_num); linarith
            linarith [log_two_lt_d9]
          have ha : c' j ≤ c j + 12 := sqrt_le_iff.mpr ⟨by linarith [m j], by nlinarith [m j]⟩
          have qj : sqrt q ≤ 71 / 100 * sqrt d := sqrt_le_iff.mpr ⟨by positivity, by nlinarith [iJ r.le]⟩
          nlinarith [iI q, iI d, m j]
        have qh : cb (y - x₀) (v j) = cb (x - x₀) (v j) + cb (y - x) (v j) := by
          simp only [cb, Pi.sub_apply, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [qh, hdcard]
        exact (iR _ _).trans ((add_le_add hp (q8 ▸ hr)).trans <| by rw [← add_mul]; exact iD l (iQ _))
end a5
end
open a5

section

namespace ae

open scoped Interval
open Real Set MeasureTheory intervalIntegral

lemma dy (ω : ℝ) (hω : ω ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -cos (ω * y) / ω)
      (sin (ω * x)) x := by
  simpa [hω] using ((hasDerivAt_const_mul ω).cos.neg.div_const ω)

lemma aW {h h' : ℝ → ℝ} {a b : ℝ} {n : ℕ} (y : 0 < n) (d : a ≤ b)
    (g : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x) (l : ContinuousOn h' (Icc a b))
    (c : ∀ x ∈ Icc a b, 0 ≤ h' x) (j : cos ((2 * (n : ℝ)) * b) = cos ((2 * (n : ℝ)) * a)) :
    |∫ x in a..b, h x * sin ((2 * (n : ℝ)) * x)| ≤ |h b - h a| / n := by
  let ω : ℝ := 2 * (n : ℝ); have hω : 0 < ω := by dsimp [ω]; positivity
  let v (x : ℝ) := -cos (ω * x) / ω
  have f : IntervalIntegrable h' volume a b := l.intervalIntegrable_of_Icc d
  have m : ∀ x ∈ uIcc a b, HasDerivAt h (h' x) x := by simpa [uIcc_of_le d] using g
  have p : ∀ x ∈ uIcc a b, HasDerivAt v (sin (ω * x)) x := fun x _ ↦ dy ω hω.ne' x
  have u := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b) m p f
    ((continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) _ _)
  have q := integral_eq_sub_of_hasDerivAt m f
  have k : 0 ≤ h b - h a := by rw [← q]; exact intervalIntegral.integral_nonneg d c
  have w (x : ℝ) : |v x| ≤ 1 / ω := by
    dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hω]; exact iE (abs_cos_le_one _) hω.le
  have s : |∫ x in a..b, h' x * v x| ≤ (h b - h a) / ω :=
    (intervalIntegral.abs_integral_le_integral_abs d).trans
      ((integral_mono_on d ((f.mul_continuousOn ((continuous_cos.comp (continuous_const.mul continuous_id)).neg.div_const _).continuousOn).abs)
        (f.mul_const _) fun x r ↦ by rw [iT, iF (c x r)]; exact iC (w x) (c x r)).trans_eq
        (by rw [intervalIntegral.integral_mul_const, q]; ring))
  have t : |h b * v b - h a * v a| ≤ (h b - h a) / ω := by
    rw [show h b * v b - h a * v a = cos (ω * a) * (h a - h b) / ω by dsimp [v, ω] at j ⊢; rw [j]; ring,
      abs_div, iT, iS, iF k, abs_of_pos hω]
    exact iE (mul_le_of_le_one_left k (abs_cos_le_one _)) hω.le
  change |∫ x in a..b, h x * sin (ω * x)| ≤ |h b - h a| / n
  rw [u]; exact (abs_sub _ _).trans ((add_le_add t s).trans_eq (by rw [iF k]; dsimp [ω]; field_simp; ring))
lemma aX
    {h h' : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (l : 0 < n) (j : a ≤ b)
    (d : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x)
    (f : ContinuousOn h' (Icc a b))
    (c : ∀ x ∈ Icc a b, h' x ≤ 0)
    (g : cos ((2 * (n : ℝ)) * b) = cos ((2 * (n : ℝ)) * a)) :
    |∫ x in a..b, h x * sin ((2 * (n : ℝ)) * x)| ≤
      |h b - h a| / n := by
  have h := aW
    (h := fun x ↦ -h x) (h' := fun x ↦ -h' x) l j
    (fun x k ↦ (d x k).neg) f.neg
    (fun x k ↦ neg_nonneg.mpr (c x k)) g
  simpa only [neg_mul, intervalIntegral.integral_neg, abs_neg, neg_sub_neg,
    iS] using h
lemma gx
    {m : ℕ} {A B E : ℕ → ℝ} {n : ℕ} (d : 0 < n)
    (a : ∀ k < m, E k ≤ (B k - A k) / n)
    (b : ∀ k < m, B k ≤ A (k + 1)) :
    ∑ k ∈ range m, E k ≤ (A m - A 0) / n := by
  calc
    ∑ k ∈ range m, E k ≤
        ∑ k ∈ range m, (B k - A k) / n := by
      exact sum_le_sum fun k c ↦ a k (Finset.mem_range.mp c)
    _ ≤ ∑ k ∈ range m, (A (k + 1) - A k) / n := by
      refine sum_le_sum fun k c ↦ iE ?_ (by positivity)
      exact iU (b k (Finset.mem_range.mp c)) _
    _ = (A m - A 0) / n := by
      rw [← sum_div]
      congr 1
      simpa using sum_range_sub A m
lemma eY {value main error : ℝ}
    (hvalue : value = main + error)
    (hmain_lower : 4 / 3 ≤ |main|)
    (hmain_upper : |main| ≤ 4)
    (herror : |error| ≤ 2 / 3) :
    2 / 3 ≤ |value| ∧ |value| ≤ 5 := by
  subst value
  constructor
  · have a : |main| ≤ |main + error| + |error| := by
      calc
        |main| = |(main + error) - error| := by ring_nf
        _ ≤ |main + error| + |error| := abs_sub _ _
    linarith
  · have b : |main + error| ≤ |main| + |error| :=
      iR main error
    linarith
end ae

end

open ae


section

namespace ak

def f4 (j : ℕ) : ℕ := 2 * j + 1
def fb (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ := ∑ j ∈ range n, a j * sin ((f4 j : ℝ) * θ)
def f3 (l n : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ j ∈ range n, (a j : ℂ) * (((f4 j : ℝ) : ℂ) * Complex.I) ^ l * Complex.exp ((((f4 j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
def f9 (l n : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ := (f3 l n a θ).im

lemma f5 {n j : ℕ} (a : j ∈ range n) : f4 j ≤ 2 * n := by
  simp only [j5] at a; simp only [f4]; omega
lemma aZ (l n : ℕ) (a : ℕ → ℝ) (A : ℝ)
    (d : ∀ j < n, |a j| ≤ A) (b : 0 ≤ A) (θ : ℝ) :
    |f9 l n a θ| ≤ n * A * (2 * n : ℝ) ^ l := by
  refine (abs_im_le_norm _).trans ((norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ A * (2 * n : ℝ) ^ l) fun j c ↦ ?_).trans (by simp [mul_assoc])))
  rw [norm_mul, norm_mul, norm_pow, norm_exp_ofReal_mul_I, mul_one, Complex.norm_mul,
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ f4 j), norm_I, mul_one, Complex.norm_real, iZ]
  exact mul_le_mul (d j (Finset.mem_range.mp c)) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast f5 c) l) (by positivity) b
lemma b0 {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (x θ : ℝ)
    (r : |θ - x| ≤ π / (64 * n))
    (u : ∀ l : ℕ, |f9 l n a x| ≤ (65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l) :
    |fb n a θ| ≤ 72 * sqrt n := by
  let h : ℝ := θ - x; let q : ℝ := |h| * (2 * n : ℝ)
  have hθ : x + h = θ := by dsimp [h]; ring
  have q7 : 0 ≤ q := iK (iP _) (by positivity)
  have hq : q ≤ 11 / 112 := by
    have qe : (0 : ℝ) < n := by exact_mod_cast hn
    have qa : π < 22 / 7 := iG Real.pi_lt_d20 (by norm_num)
    calc q ≤ (π / (64 * n)) * (2 * n) := iD r (by positivity)
      _ = π / 32 := by field_simp; ring
      _ ≤ 11 / 112 := by linarith
  have t (y : ℝ) : f9 0 n a y = fb n a y := by
    simp only [f9, f3, fb, pow_zero, mul_one]
    change imLm (∑ j ∈ range n, (a j : ℂ) * Complex.exp ((((f4 j : ℝ) * y : ℝ) : ℂ) * Complex.I)) = _
    rw [map_sum imLm]; exact sum_congr rfl fun j _ ↦ by
      change ((a j : ℂ) * Complex.exp ((((f4 j : ℝ) * y : ℝ) : ℂ) * Complex.I)).im = _
      rw [mul_im]; simp [Complex.exp_im]
  have c : HasSum (fun l : ℕ ↦ f9 l n a x * h ^ l / l.factorial) (fb n a θ) := by
    have z : HasSum (fun l : ℕ ↦ f3 l n a x * (h : ℂ) ^ l / l.factorial) (f3 0 n a (x + h)) := by
      have q0 := hasSum_sum (s := range n) fun j _ ↦
        (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp ((((f4 j : ℝ) : ℂ) * Complex.I) * (h : ℂ))).mul_left
          ((a j : ℂ) * Complex.exp ((((f4 j : ℝ) * x : ℝ) : ℂ) * Complex.I))
      have h1 : (fun l : ℕ ↦ f3 l n a x * (h : ℂ) ^ l / l.factorial) =
          fun l ↦ ∑ j ∈ range n, ((a j : ℂ) * Complex.exp ((((f4 j : ℝ) * x : ℝ) : ℂ) * Complex.I)) *
            (((((f4 j : ℝ) : ℂ) * Complex.I) * (h : ℂ)) ^ l / l.factorial) := by
        funext l; simp only [f3, sum_mul, sum_div]
        exact sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
      have h2 : f3 0 n a (x + h) =
          ∑ j ∈ range n, ((a j : ℂ) * Complex.exp ((((f4 j : ℝ) * x : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((((f4 j : ℝ) : ℂ) * Complex.I) * (h : ℂ)) := by
        simp only [f3, pow_zero, mul_one]
        exact sum_congr rfl fun j _ ↦ by
          rw [show ((((f4 j : ℝ) * (x + h) : ℝ) : ℂ) * Complex.I) =
            ((((f4 j : ℝ) * x : ℝ) : ℂ) * Complex.I) + (((f4 j : ℝ) : ℂ) * Complex.I * (h : ℂ)) by push_cast; ring,
            Complex.exp_add]; ring
      rw [h1, h2]; exact q0
    rw [← hθ, ← t]
    have q5 := Complex.hasSum_im z
    have w : (fun l : ℕ ↦ f9 l n a x * h ^ l / l.factorial) =
        fun l ↦ (f3 l n a x * (h : ℂ) ^ l / l.factorial).im := by
      funext l
      rw [show f3 l n a x * (h : ℂ) ^ l / l.factorial =
        f3 l n a x * ((h ^ l / l.factorial : ℝ) : ℂ) by push_cast; ring, mul_im]
      simp only [f9, ofReal_re, ofReal_im, mul_zero, zero_add, mul_div_assoc]
    rw [w]; exact q5
  have d : ∀ l, 2 ≤ l → 65 + 2 * l ≤ 35 * l.factorial := fun l hl ↦ by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have w : 1 ≤ m.factorial := Nat.factorial_pos m
      have qf : 3 * m.factorial ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.factorial_succ]; omega
  have p : |q| < 1 := by rw [iF q7]; linarith
  have g : Summable (fun l : ℕ ↦ q ^ l) := summable_geometric_of_norm_lt_one (by simpa [iZ] using p)
  have b : Summable (fun l : ℕ ↦ (65 + 2 * l : ℝ) * q ^ l / l.factorial) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) (g.mul_left 67)
    have hc : (65 + 2 * l : ℝ) ≤ 67 * l.factorial := by
      exact_mod_cast (show 65 + 2 * l ≤ 67 * l.factorial by
        by_cases h2 : l < 2
        · interval_cases l <;> norm_num
        · exact (d l (by omega)).trans (Nat.mul_le_mul_right _ (by norm_num)))
    have w : (0 : ℝ) < l.factorial := by positivity
    exact (iE (iD hc (by positivity)) w.le).trans_eq (by field_simp)
  have v : ∑' l : ℕ, (65 + 2 * l : ℝ) * q ^ l / l.factorial ≤ 72 := by
    rw [← b.sum_add_tsum_nat_add 2]
    have f : Summable (fun k : ℕ ↦ (35 : ℝ) * q ^ (k + 2)) := (g.mul_left (35 * q ^ 2)).congr fun k ↦ by rw [pow_add]; ring
    have q2 : ∑' k : ℕ, (65 + 2 * ((k + 2 : ℕ) : ℝ)) * q ^ (k + 2) / (k + 2).factorial ≤ ∑' k : ℕ, (35 : ℝ) * q ^ (k + 2) :=
      Summable.tsum_le_tsum (fun k ↦ by
        have hc : (65 + 2 * ((k + 2 : ℕ) : ℝ)) ≤ 35 * (k + 2).factorial := by exact_mod_cast d (k + 2) (by omega)
        have w : (0 : ℝ) < (k + 2).factorial := by positivity
        exact (iE (iD hc (by positivity)) w.le).trans_eq (by field_simp))
        ((summable_nat_add_iff 2).2 b) f
    have q4 : ∑ l ∈ range 2, (65 + 2 * l : ℝ) * q ^ l / l.factorial = 65 + 67 * q := by norm_num [sum_range_succ]
    have qb : ∑' k : ℕ, (35 : ℝ) * q ^ (k + 2) = 35 * q ^ 2 / (1 - q) := by
      rw [show (∑' k : ℕ, (35 : ℝ) * q ^ (k + 2)) = 35 * q ^ 2 * ∑' k : ℕ, q ^ k by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_add]; ring,
        tsum_geometric_of_norm_lt_one (by simpa [iZ] using p)]; field_simp
    have q9 : 35 * q ^ 2 / (1 - q) ≤ 72 - (65 + 67 * q) := (iN (by linarith)).mpr (by nlinarith)
    linarith
  have q6 : Summable (fun l : ℕ ↦ ((65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l) * |h| ^ l / l.factorial) :=
    (b.mul_left (sqrt n)).congr fun l ↦ by dsimp [q]; rw [mul_pow]; ring
  have q1 := c.norm_le_of_bounded q6.hasSum fun l ↦ by
    rw [iZ, abs_div, iT, abs_pow, iF (Nat.cast_nonneg _)]
    exact iE (iD (u l) (by positivity)) (by positivity)
  rw [iZ] at q1
  refine q1.trans ?_
  rw [show (∑' l : ℕ, ((65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l) * |h| ^ l / l.factorial) =
      sqrt n * ∑' l : ℕ, (65 + 2 * l : ℝ) * q ^ l / l.factorial by
    rw [← tsum_mul_left]; exact tsum_congr fun l ↦ by dsimp [q]; rw [mul_pow]; ring]
  exact (iC v (iI n)).trans_eq (by ring)
end ak

end

open ak


section

namespace ai

open scoped Interval
open Set

section

def K : ℝ := 2 ^ 7

@[simp] lemma aM : K = 128 := by norm_num [K]

abbrev aQ := ℝ × ℝ

def aG (I : aQ) (θ : ℝ) : Prop :=
  θ ∈ Icc I.1 I.2

structure aH (n : ℕ) where
  base : Finset aQ
  ib : ∀ I ∈ base, I.1 ≤ I.2

  iA : ∀ I ∈ base, I.1 < I.2
  io : ∀ I ∈ base, 0 ≤ I.1 ∧ I.2 ≤ π / 2
  ip : ∀ I ∈ base, ∃ a b : ℤ,
    I.1 = (a : ℝ) * π / n ∧ I.2 = (b : ℝ) * π / n
  iB : ∀ I ∈ base, I.2 - I.1 ≤ 6 * π / n
  ij : Set.Pairwise ((↑base : Set aQ))
    (fun I J ↦ ∀ x ∈ Icc I.1 I.2, ∀ y ∈ Icc J.1 J.2,
      π / n ≤ |x - y|)
  h7 : ∀ I ∈ base,
    100 * π / n ≤ I.1 ∧ I.2 ≤ π / 2 - 100 * π / n

def aI {n : ℕ} (F : aH n) (θ : ℝ) : Prop :=
  ∃ I ∈ F.base,
    aG I θ ∨ aG I (-θ) ∨
      aG I (π - θ) ∨ aG I (θ - π)

def dh {n : ℕ} (F : aH n) (j : Fin n) :
    ↥F.base → ℝ :=
  fun I ↦ 4 * K * sqrt n *
    ∫ θ in I.1.1..I.1.2,
      sin ((f4 j : ℝ) * θ)

lemma eH {n : ℕ} (m : 0 < n)
    (F : aH n) (j : Fin n) :
    ‖dh F j‖ ≤
      24 * K * π * sqrt n / n := by
  rw [pi_norm_le_iff_of_nonneg]
  · intro I
    rw [iZ]
    simp only [dh, iT]
    have d :
        ‖∫ θ in I.1.1..I.1.2,
            sin ((f4 j : ℝ) * θ)‖ ≤
          I.1.2 - I.1.1 := by
      have h := norm_integral_le_of_norm_le_const
        (a := I.1.1) (b := I.1.2) (C := (1 : ℝ))
        (f := fun θ : ℝ ↦
          sin ((f4 j : ℝ) * θ))
        (fun θ hθ ↦ by
          simpa [iZ] using
            abs_sin_le_one
              ((f4 j : ℝ) * θ))
      simpa [iF (sub_nonneg.2 (F.ib I I.2))] using h
    have g := F.iB I I.2
    have k : (0 : ℝ) < n := by exact_mod_cast m
    have l : (0 : ℝ) ≤ K := by norm_num [K]
    have c : 0 ≤ 4 * K * sqrt n := by positivity
    calc
      |4| * |K| * |sqrt ↑n| *
          |∫ θ in I.1.1..I.1.2,
            sin ((f4 ↑j : ℝ) * θ)| ≤
          (4 * K * sqrt n) * (I.1.2 - I.1.1) := by
            rw [iF (by norm_num : (0 : ℝ) ≤ 4),
              iF (by norm_num [K] : (0 : ℝ) ≤ K),
              iF (iI _)]
            exact iC d c
      _ ≤ (4 * K * sqrt n) * (6 * π / n) := by
            exact iC g c
      _ = 24 * K * π * sqrt n / n := by ring
  · have l : (0 : ℝ) ≤ K := by norm_num [K]
    positivity
def dj {n : ℕ} (F : aH n)
    (α : ↥F.base → ℝ) (j : ℕ) : ℝ :=
  if _hj : j < n then
    ∑ I : ↥F.base,
      α I * (4 * K * sqrt n *
        ∫ θ in I.1.1..I.1.2,
          sin ((f4 j : ℝ) * θ))
  else 0

lemma dk {n : ℕ} (F : aH n)
    (α : ↥F.base → ℝ) (j : Fin n) :
    dj F α j = cb α (dh F j) := by
  simp [dj, dh, cb, j.isLt]

def gD {n : ℕ} (F : aH n)
    (α : ↥F.base → ℝ) (θ : ℝ) : ℝ :=
  fb n (dj F α) θ

structure aw {n : ℕ}
    (F : aH n) (c : Fin n → ℝ) : Prop where
  ig : ∀ j, 0 ≤ c j
  h9 : (∑ j, exp (-(c j) ^ 2 / 196)) ≤
    (Fintype.card ↥F.base : ℝ) / 16
  il : ∀ j,
    (c j + 30) * sqrt (Fintype.card ↥F.base) *
      ‖dh F j‖ ≤ 1

lemma d9 {n : ℕ} (g : 0 < n)
    (F : aH n) (c : Fin n → ℝ)
    (f : ∀ j, 0 ≤ c j)
    (b : (∑ j, exp (-(c j) ^ 2 / 196)) ≤
      (Fintype.card ↥F.base : ℝ) / 16)
    (a : ∀ j,
      (c j + 30) * sqrt (Fintype.card ↥F.base) *
        (24 * K * π * sqrt n / n) ≤ 1) :
    aw F c := by
  refine ⟨f, b, ?_⟩
  intro j
  have d : 0 ≤
      (c j + 30) * sqrt (Fintype.card ↥F.base) :=
    iK (by linarith [f j]) (iI _)
  exact (iC (eH g F j) d).trans
    (a j)
lemma cR {n : ℕ} (F : aH n)
    (c : Fin n → ℝ) (d : aw F c)
    (f : ∀ (I : Type) [Fintype I] [DecidableEq I],
      aP I (Fin n)) :
    ∃ α : ↥F.base → ℝ,
      a5.aL α ∧ ∀ j < n, |dj F α j| ≤ 1 := by
  classical
  have a : aE (0 : ↥F.base → ℝ) := by
    intro I
    simp
  obtain ⟨α, hα, herror⟩ :=
    dD f
      (dh F) (0 : ↥F.base → ℝ) c a
      d.ig d.h9
  refine ⟨α, hα, ?_⟩
  intro j g
  let b : Fin n := ⟨j, g⟩
  rw [dk F α b]
  simpa [b] using (herror b).trans (d.il b)
structure ad {n : ℕ} (F : aH n)
    (α : ↥F.base → ℝ) where
  main : ℝ → ℝ
  error : ℝ → ℝ
  hW : ∀ θ,
    gD F α θ =
      (K * sqrt n) * (main θ + error θ)
  i5 : ∀ θ, aI F θ → 4 / 3 ≤ |main θ|
  i6 : ∀ θ, |main θ| ≤ 4
  hY : ∀ θ, |error θ| ≤ 2 / 3

lemma gH {n : ℕ} (_hn : 0 < n)
    (F : aH n) (α : ↥F.base → ℝ)
    (a : ad F α) :
    (∀ θ, aI F θ →
      (2 * K / 3) * sqrt n ≤ |gD F α θ|) ∧
    (∀ θ, |gD F α θ| ≤ 5 * K * sqrt n) := by
  constructor
  · intro θ hθ
    have b := eY
      (value := a.main θ + a.error θ)
      (main := a.main θ) (error := a.error θ)
      (hvalue := (rfl : a.main θ + a.error θ =
        a.main θ + a.error θ))
      (hmain_lower := a.i5 θ hθ)
      (hmain_upper := a.i6 θ)
      (herror := a.hY θ)
    rw [a.hW θ, iT]
    have d : 0 ≤ K := by norm_num [K]
    have c : 0 ≤ K * sqrt n := iK d
      (iI _)
    rw [iF c]
    calc
      (2 * K / 3) * sqrt n = (K * sqrt n) * (2 / 3) := by ring
      _ ≤ (K * sqrt n) * |a.main θ + a.error θ| :=
        iC b.1 c
  · intro θ
    have b : |a.main θ + a.error θ| ≤ 5 := by
      calc
        |a.main θ + a.error θ| ≤
            |a.main θ| + |a.error θ| := iR _ _
        _ ≤ 4 + 2 / 3 :=
          add_le_add (a.i6 θ) (a.hY θ)
        _ ≤ 5 := by norm_num
    rw [a.hW θ, iT]
    have d : 0 ≤ K := by norm_num [K]
    have c : 0 ≤ K * sqrt n := iK d
      (iI _)
    rw [iF c]
    calc
      (K * sqrt n) * |a.main θ + a.error θ|
          ≤ (K * sqrt n) * 5 :=
        iC b c
      _ = 5 * K * sqrt n := by ring
def c9 (n l : ℕ) (θ : ℝ) : Fin n → ℝ :=
  fun j ↦
    ((((((f4 j : ℝ) : ℂ) * Complex.I) ^ l) *
      Complex.exp ((((f4 j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I))).im

structure aR (n : ℕ) (G : Type) [Fintype G] where
  point : G → ℝ
  ic : G × Fin n → ℝ
  ig : ∀ q, 0 ≤ ic q
  h9 : (∑ q, exp (-(ic q) ^ 2 / 196)) ≤ (n : ℝ) / 16
  ie : ∀ g l, ic (g, l) + 30 ≤ 65 + 2 * (l : ℕ)
  cover : ∀ (a : ℕ → ℝ) (θ : ℝ), ∃ g θ',
    |θ' - point g| ≤ π / (64 * n) ∧
      |fb n a θ| =
        |fb n a θ'|

lemma fa (n l : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    f9 l n a θ =
      cb (fun j : Fin n ↦ a j)
        (c9 n l θ) := by
  classical
  simp only [f9,
    f3,
    c9, cb]
  change imLm
      (∑ j ∈ range n, (a j : ℂ) *
        (((f4 j : ℝ) : ℂ) * Complex.I) ^ l *
          Complex.exp ((((f4 j : ℝ) * θ : ℝ) : ℂ) *
            Complex.I)) = _
  rw [map_sum imLm]
  change (∑ j ∈ range n,
    ((a j : ℂ) *
      (((f4 j : ℝ) : ℂ) * Complex.I) ^ l *
        Complex.exp ((((f4 j : ℝ) * θ : ℝ) : ℂ) *
          Complex.I)).im) = _
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ((a j : ℂ) *
      (((f4 j : ℝ) : ℂ) * Complex.I) ^ l *
        Complex.exp ((((f4 j : ℝ) * θ : ℝ) : ℂ) *
          Complex.I)).im) n]
  apply sum_congr rfl
  intro j b
  rw [mul_assoc, mul_im]
  simp
lemma eD {n l : ℕ} (θ : ℝ) :
    ‖c9 n l θ‖ ≤ (2 * n : ℝ) ^ l := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [iZ]
  have b := abs_im_le_norm
    ((((((f4 j : ℝ) : ℂ) * Complex.I) ^ l) *
      Complex.exp ((((f4 j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)))
  change |((((((f4 j : ℝ) : ℂ) * Complex.I) ^ l) *
      Complex.exp ((((f4 j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I))).im| ≤ _
  refine b.trans ?_
  simp only [norm_mul, norm_pow, norm_I, mul_one,
      norm_exp_ofReal_mul_I]
  rw [Complex.norm_real, iZ, iF (by positivity)]
  have a : (f4 j : ℝ) ≤ 2 * n := by
    exact_mod_cast f5
      (Finset.mem_range.2 j.isLt)
  exact pow_le_pow_left₀ (by positivity) a l
lemma ff (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    fb n (a - b) θ =
      fb n a θ -
        fb n b θ := by
  classical
  simp only [fb, Pi.sub_apply, sub_mul,
    sum_sub_distrib]

lemma fd (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    fb n a (-θ) =
      -fb n a θ := by
  classical
  simp [fb, mul_neg]

lemma fe (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    fb n a (π - θ) =
      fb n a θ := by
  classical
  simp only [fb]
  apply sum_congr rfl
  intro j c
  congr 1
  rw [mul_sub]
  have b :
      (f4 j : ℝ) * π -
          (f4 j : ℝ) * θ =
        (f4 j : ℕ) * π -
          (f4 j : ℝ) * θ := by
    norm_num
  rw [b, Real.sin_nat_mul_pi_sub]
  simp [f4, pow_add]
lemma fc (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    fb n a (θ + π) =
      -fb n a θ := by
  classical
  simp only [fb, mul_add]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j b
  rw [show (f4 j : ℝ) * θ +
      (f4 j : ℝ) * π =
      (f4 j : ℝ) * θ +
        (f4 j : ℕ) * π by norm_num,
    Real.sin_add_nat_mul_pi]
  simp [f4, pow_add]
lemma cQ
    (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    ∃ θ' ∈ Icc 0 (π / 2),
      |fb n a θ| =
        |fb n a θ'| := by
  let x := toIcoMod j1 0 θ
  have d : x ∈ Ico (0 : ℝ) π := by
    simpa [x] using toIcoMod_mem_Ico j1 0 θ
  have c : Function.Periodic
      (fun y : ℝ ↦ |fb n a y|) π := by
    intro y
    change |fb n a (y + π)| =
      |fb n a y|
    rw [fc n a y, abs_neg]
  have b : |fb n a θ| =
      |fb n a x| := by
    have f := toIcoMod_add_toIcoDiv_zsmul j1 0 θ
    rw [← f]
    exact c.zsmul (toIcoDiv j1 0 θ) x
  by_cases hx : x ≤ π / 2
  · exact ⟨x, ⟨show (0 : ℝ) ≤ x from d.1, hx⟩, b⟩
  · refine ⟨π - x, ?_, ?_⟩
    · constructor
      · linarith [d.2]
      · linarith
    · rw [b, fe]
lemma cX {n : ℕ} (y : 0 < n) {G : Type} [Fintype G] [DecidableEq G] (b : aR n G)
    (k : ℕ → ℝ) (p : ∀ j < n, |k j| ≤ 1)
    (w : ∀ (I : Type) [Fintype I] [DecidableEq I], aP I (G × Fin n)) :
    ∃ c : ℕ → ℝ, (∀ j, c j = 1 ∨ c j = -1) ∧ ∀ θ, |fb n c θ - fb n k θ| ≤ 72 * sqrt n := by
  classical
  let x₀ : Fin n → ℝ := fun j ↦ k j
  let v : G × Fin n → Fin n → ℝ := fun q ↦ c9 n q.2 (b.point q.1)
  obtain ⟨d, t, u⟩ := dD w v x₀ b.ic
    (fun j ↦ p j j.isLt) b.ig (by simpa using b.h9)
  let c : ℕ → ℝ := fun j ↦ if m : j < n then d ⟨j, m⟩ else 1
  refine ⟨c, fun j ↦ by by_cases m : j < n <;> simp [c, m]; exact t ⟨j, m⟩, fun θ ↦ ?_⟩
  let a := c - k
  obtain ⟨g, θ', hnear, habs⟩ := b.cover a θ
  have r (l : ℕ) : |f9 l n a (b.point g)| ≤ (65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l := by
    by_cases f : l < n
    · have s : cb (d - x₀) (v (g, ⟨l, f⟩)) = f9 l n a (b.point g) := by
        rw [fa]; exact congrArg (fun z ↦ cb z (c9 n l (b.point g))) (funext fun j ↦ by simp [a, c, x₀, j.isLt])
      rw [← s]
      have x : |cb (d - x₀) (v (g, ⟨l, f⟩))| ≤ (b.ic (g, ⟨l, f⟩) + 30) * sqrt n * ‖v (g, ⟨l, f⟩)‖ := by
        simpa [v] using u (g, ⟨l, f⟩)
      exact x.trans (mul_le_mul
        (iD (b.ie g ⟨l, f⟩) (iI _))
        (by simpa [v] using eD (n := n) (l := l) (b.point g))
        (iQ _) (iK (by linarith [b.ig (g, ⟨l, f⟩)]) (iI _)))
    · have hc : ∀ j < n, |a j| ≤ 2 := fun j m ↦ by
        have x : |c j| = 1 := by rcases (by simp only [c, dif_pos m]; exact t ⟨j, m⟩ : c j = 1 ∨ c j = -1) with h | h <;> simp [h]
        exact (abs_sub _ _).trans (by linarith [p j m])
      have hs : 1 ≤ sqrt n := by rw [one_le_sqrt]; exact_mod_cast y
      have f' : (n : ℝ) ≤ l := by exact_mod_cast Nat.le_of_not_gt f
      exact (aZ l n a 2 hc (by norm_num) (b.point g)).trans
        (iD (by nlinarith) (by positivity))
  rw [← ff, habs]; exact b0 y a (b.point g) θ' hnear r
end

end ai

end

open ai


section

namespace a4

open Set

section

def fk (t : ℕ) : ℕ := 2 ^ (t + 11) + 2 ^ t - 1

def c0 (γ : ℝ) : ℝ :=
  (1 / 2 ^ 8 : ℝ) * γ ^ 3 * sqrt γ

def gI (n : ℕ) (γ : ℝ) : ℝ :=
  c0 γ * sqrt n

structure aO (n t : ℕ) (γ : ℝ) : Prop where
  i7 : 0 < n
  ik : Odd t
  hX : γ * n = fk t
  i2 : (1 / 2 ^ 43 : ℝ) < γ
  i4 : γ ≤ (1 / 2 ^ 40 : ℝ)

lemma aO.i3 {n t : ℕ} {γ : ℝ}
    (h : aO n t γ) : 0 < γ :=
  iG (by positivity : (0 : ℝ) < 1 / 2 ^ 43) h.i2.le

lemma c1 {γ : ℝ} (hγ : 0 < γ) :
    0 < c0 γ := by
  simp only [c0]
  positivity

lemma gK {n : ℕ} {γ : ℝ}
    (a : 0 < n) (hγ : 0 < γ) : 0 < gI n γ := by
  simp only [gI]
  exact mul_pos (c1 hγ) (sqrt_pos.2 (by exact_mod_cast a))
lemma aO.iw {n t : ℕ} {γ : ℝ}
    (h : aO n t γ) : au n t γ where
  ik := h.ik
  i3 := h.i3
  i1 := h.i4
  hX := by simpa [fk, dm] using h.hX

lemma aO.eta_pos {n t : ℕ} {γ : ℝ}
    (h : aO n t γ) :
    0 < 2 * (cH t : ℝ) * π / n := by
  have b : (0 : ℝ) < n := by exact_mod_cast h.i7
  have a : (0 : ℝ) < cH t := by
    exact_mod_cast (show 0 < cH t by simp [cH])
  exact iM (mul_pos (mul_pos (by norm_num) a) j1) b
lemma aO.ix {n t : ℕ} {γ : ℝ}
    (h : aO n t γ) :
    2 * (cH t : ℝ) * π / n < 1 / 2048 := by
  have c : (0 : ℝ) < n := by exact_mod_cast h.i7
  have a : (2 * cH t : ℝ) ≤ γ * n := by
    rw [h.hX]
    exact_mod_cast (show 2 * cH t ≤ fk t by
      rw [fk, gP]
      have f : 0 < 2 ^ t := by positivity
      omega)
  have d : π < 4 := pi_lt_four
  have b : γ ≤ 1 / 2 ^ 40 := h.i4
  have hγ : 0 < γ := h.i3
  calc
    2 * (cH t : ℝ) * π / n ≤
        (γ * n) * π / n := by
      gcongr
    _ = γ * π := by field_simp
    _ < γ * 4 := by gcongr
    _ ≤ (1 / 2 ^ 40 : ℝ) * 4 := by gcongr
    _ < 1 / 2048 := by norm_num
lemma aO.iy {n t : ℕ} {γ : ℝ}
    (h : aO n t γ) :
    (15 / 16 : ℝ) * (γ * n) < 2 * cH t := by
  rw [h.hX]
  have b : 15 * fk t < 16 * (2 * cH t) := by
    rw [fk, cH]
    have c : 0 < 2 ^ t := by positivity
    rw [show 2 ^ (t + 11) = 2 ^ t * 2 ^ 11 by rw [pow_add],
      show 2 ^ (t + 10) = 2 ^ t * 2 ^ 10 by rw [pow_add]]
    norm_num
    omega
  have a : (15 : ℝ) * fk t < 16 * (2 * cH t) := by
    exact_mod_cast b
  norm_num at a ⊢
  nlinarith
lemma gp (t : ℕ) :
    sqrt (2 * (cH t : ℝ)) =
      32 * sqrt (2 ^ (t + 1) : ℝ) := by
  have a : (2 * (cH t : ℝ)) = (2 ^ (t + 1) : ℝ) * 32 ^ 2 := by
    norm_num [cH, pow_add]
    ring
  rw [a, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ (t + 1)),
    sqrt_sq_eq_abs, iF (by norm_num : (0 : ℝ) ≤ 32)]
  ring
lemma aO.iz {n t : ℕ} {γ : ℝ} (h : aO n t γ) :
    gI n γ ≤ sqrt (2 ^ (t + 1) : ℝ) * (2 * (cH t : ℝ) * π / n) ^ 3 / 128 := by
  let A : ℝ := γ * n; let B : ℝ := 2 * cH t
  have a : (0 : ℝ) < n := by exact_mod_cast h.i7
  have hγ := h.i3
  have f : 0 < A := mul_pos hγ a
  have m : 0 < B := by have r : (0 : ℝ) < cH t := (by exact_mod_cast (show 0 < cH t by simp [cH])); dsimp [B]; positivity
  have q : (15 / 16 : ℝ) * A < B := by simpa [A, B] using h.iy
  have g : (15 / 16 : ℝ) * sqrt A < sqrt B := by
    nlinarith [iI A, iI B, iJ f.le, iJ m.le]
  have j : (15 / 16 : ℝ) ^ 3 * A ^ 3 < B ^ 3 := by
    simpa only [mul_pow] using pow_lt_pow_left₀ q (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have p : (15 / 16 : ℝ) ^ 4 * (A ^ 3 * sqrt A) < B ^ 3 * sqrt B :=
    (by ring : _ = ((15 / 16 : ℝ) ^ 3 * A ^ 3) * ((15 / 16 : ℝ) * sqrt A)).trans_lt
      (mul_lt_mul j g.le (by positivity) (by positivity))
  have b : (3 : ℝ) ^ 3 < π ^ 3 := by nlinarith [Real.pi_gt_three, iO (π - 3)]
  have l : 16 * (A ^ 3 * sqrt A) < π ^ 3 * (B ^ 3 * sqrt B) :=
    (mul_lt_mul_of_pos_right (by norm_num : (16 : ℝ) < 3 ^ 3 * (15 / 16 : ℝ) ^ 4) (by positivity)).trans
      ((by ring : _ = 3 ^ 3 * ((15 / 16 : ℝ) ^ 4 * (A ^ 3 * sqrt A))).trans_lt
        ((mul_lt_mul_of_pos_right b (by positivity)).trans (mul_lt_mul_of_pos_left p (by positivity))))
  have k : (1 / 256 : ℝ) * γ ^ 3 * sqrt γ * sqrt n = (16 * (A ^ 3 * sqrt A)) / (4096 * n ^ 3) := by
    rw [show sqrt γ * sqrt n = sqrt A by dsimp [A]; rw [← sqrt_mul hγ.le] |>.symm]
    dsimp [A]; field_simp [a.ne']; ring
  have d : sqrt (2 ^ (t + 1) : ℝ) * (B * π / n) ^ 3 / 128 = (π ^ 3 * (B ^ 3 * sqrt B)) / (4096 * n ^ 3) := by
    have : sqrt (2 ^ (t + 1) : ℝ) = sqrt B / 32 := by linarith [show sqrt B = 32 * sqrt (2 ^ (t + 1) : ℝ) by simpa [B] using gp t]
    rw [this]; field_simp [a.ne']; ring
  have c : (1 / 256 : ℝ) * γ ^ 3 * sqrt γ * sqrt n < sqrt (2 ^ (t + 1) : ℝ) * (B * π / n) ^ 3 / 128 := by
    rw [k, d]; exact div_lt_div_of_pos_right l (by positivity)
  norm_num [gI, c0, B] at c ⊢; exact c.le
def fH (t : ℕ) : ℝ := (sqrt (2 ^ (t + 1) : ℝ))⁻¹

def fW (r t : ℕ) (x : ℝ) : ℂ :=
  (fH t : ℂ) *
    (Complex.I / (cH t : ℝ)) ^ r *
      ((ck^[r]) (fJ t)).eval
        (gU (x / cH t))

def fX (r t : ℕ) (x : ℝ) : ℂ :=
  (fH t : ℂ) *
    (Complex.I / (cH t : ℝ)) ^ r *
      ((ck^[r]) (fM t)).eval
        (gU (x / cH t))

def eQ (t : ℕ) (x : ℝ) : ℂ :=
  gU x * fW 0 t x +
    gU (2 * x) * fX 0 t x

lemma fI (t : ℕ) : 0 < fH t := by
  simp only [fH]
  positivity

lemma eX (t : ℕ) (x : ℝ) :
    ‖fW 0 t x‖ ^ 2 +
      ‖fX 0 t x‖ ^ 2 = 1 := by
  have b := fQ t (eN (x / cH t))
  have c : (0 : ℝ) < (2 ^ (t + 1) : ℝ) := by positivity
  have d : 0 < sqrt (2 ^ (t + 1) : ℝ) := sqrt_pos.2 c
  have a := iJ c.le
  simp only [fW, fX, pow_zero,
    iterate_zero_apply, norm_one, norm_mul, Complex.norm_real, iZ,
    abs_of_pos (fI t)]
  rw [show
    (fH t * 1 * ‖(fJ t).eval (gU (x / cH t))‖) ^ 2 +
      (fH t * 1 * ‖(fM t).eval (gU (x / cH t))‖) ^ 2 =
      fH t ^ 2 *
        (‖(fJ t).eval (gU (x / cH t))‖ ^ 2 +
          ‖(fM t).eval (gU (x / cH t))‖ ^ 2) by ring,
    b]
  simp only [fH]
  field_simp
  exact a.symm
lemma eP
    (p : Polynomial ℂ) (t r : ℕ) (x : ℝ)
    (h : p.natDegree ≤ 2 ^ t)
    (c : ∀ z : ℂ, ‖z‖ = 1 →
      ‖p.eval z‖ ≤ sqrt (2 ^ (t + 1) : ℝ)) :
    ‖(fH t : ℂ) *
        (Complex.I / (cH t : ℝ)) ^ r *
        ((ck^[r]) p).eval
          (gU (x / cH t))‖ ≤ (1 / 2 ^ 10 : ℝ) ^ r := by
  have d :=
    eJ
      h c r (eN (x / cH t))
  have g : 0 < cH t := by simp [cH]
  have f : (0 : ℝ) < cH t := by exact_mod_cast g
  have j : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have a : ((2 ^ t : ℕ) : ℝ) / cH t = 1 / 2 ^ 10 := by
    rw [cI]
    push_cast
    field_simp
    norm_num
  have b : 0 ≤ (1 / (cH t : ℝ)) ^ r := by positivity
  calc
    ‖(fH t : ℂ) *
        (Complex.I / (cH t : ℝ)) ^ r *
        ((ck^[r]) p).eval
          (gU (x / cH t))‖ =
      fH t * (1 / (cH t : ℝ)) ^ r *
        ‖((ck^[r]) p).eval
          (gU (x / cH t))‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_div, norm_I]
      simp only [Complex.norm_real, iZ,
        abs_of_pos (fI t), abs_of_pos f, one_div]
    _ ≤ fH t * (1 / (cH t : ℝ)) ^ r *
        (((2 ^ t : ℕ) : ℝ) ^ r * sqrt (2 ^ (t + 1) : ℝ)) := by
      exact iC d
        (iK (fI t).le b)
    _ = (((2 ^ t : ℕ) : ℝ) / cH t) ^ r := by
      rw [fH]
      field_simp
      ring
    _ = (1 / 2 ^ 10 : ℝ) ^ r := by rw [a]
lemma eL (r t : ℕ) (x : ℝ) :
    ‖fW r t x‖ ≤ (1 / 2 ^ 10 : ℝ) ^ r := by
  apply eP (fJ t) t r x
  · rw [er]
    exact sub_le _ _
  · intro z a
    exact eF t a
lemma eM (r t : ℕ) (x : ℝ) :
    ‖fX r t x‖ ≤ (1 / 2 ^ 10 : ℝ) ^ r := by
  apply eP (fM t) t r x
  · rw [es]
    exact sub_le _ _
  · intro z a
    exact eG t a
lemma cz (t : ℕ) (θ : ℝ) :
    cx t θ =
      sqrt (2 ^ (t + 1) : ℝ) * (eQ t (2 * cH t * θ)).re := by
  have a : 0 < cH t := by simp [cH]
  have c : (cH t : ℝ) ≠ 0 := by exact_mod_cast a.ne'
  have d : sqrt (2 ^ (t + 1) : ℝ) ≠ 0 := by positivity
  have b : (2 * (cH t : ℝ) * θ) / cH t = 2 * θ := by
    field_simp [c]
  have hphase₁ : gU (2 * (cH t : ℝ) * θ) =
      gU (2 * θ) ^ cH t := by
    simp only [gU, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hphase₂ : gU (2 * (2 * (cH t : ℝ) * θ)) =
      gU (2 * θ) ^ (2 * cH t) := by
    simp only [gU, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [cy]
  simp only [eQ, fW, fX, pow_zero,
    mul_one, iterate_zero_apply, b, hphase₁, hphase₂, fH]
  rw [show
    gU (2 * θ) ^ cH t *
          ((((sqrt (2 ^ (t + 1) : ℝ))⁻¹ : ℝ) : ℂ) *
            (fJ t).eval (gU (2 * θ))) +
      gU (2 * θ) ^ (2 * cH t) *
          ((((sqrt (2 ^ (t + 1) : ℝ))⁻¹ : ℝ) : ℂ) *
            (fM t).eval (gU (2 * θ))) =
      (((sqrt (2 ^ (t + 1) : ℝ))⁻¹ : ℝ) : ℂ) *
        (gU (2 * θ) ^ cH t *
            (fJ t).eval (gU (2 * θ)) +
          gU (2 * θ) ^ (2 * cH t) *
            (fM t).eval (gU (2 * θ))) by ring]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  field_simp
lemma bZ {t k : ℕ}
    (a : k ∈ (bY t).support) :
    ((bY t).coeff k).im = 0 := by
  rw [gC] at a
  rw [eh] at a
  rcases a with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [bC t j hj]
    rcases bI hj with h | h <;> simp [h]
  · rw [bD t j hj]
    rcases bM hj with h | h <;> simp [h]
lemma cA (t : ℕ) (θ : ℝ) :
    cx t θ =
      ∑ k ∈ (bY t).support,
        ((bY t).coeff k).re * cos (k * (2 * θ)) := by
  classical
  rw [cx, eval_eq_sum, sum_def]
  change reLm
      (∑ k ∈ (bY t).support,
        (bY t).coeff k * gU (2 * θ) ^ k) = _
  rw [map_sum]
  apply sum_congr rfl
  intro k b
  have a : (gU (2 * θ) ^ k).re = cos (k * (2 * θ)) := by
    have h := congrArg re (gY (2 * θ) k)
    simpa only [add_re, ofReal_re, mul_re,
      ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, mul_one, add_zero] using h
  change ((bY t).coeff k * gU (2 * θ) ^ k).re = _
  rw [mul_re, bZ b, zero_mul, sub_zero, a]
@[simp] lemma cC (t : ℕ) (θ : ℝ) :
    cx t (-θ) = cx t θ := by
  classical
  rw [cA, cA]
  apply sum_congr rfl
  intro k a
  congr 1
  rw [show (k : ℝ) * (2 * -θ) = -((k : ℝ) * (2 * θ)) by ring,
    cos_neg]
@[simp] lemma cD (t : ℕ) (θ : ℝ) :
    cx t (π - θ) = cx t θ := by
  classical
  rw [cA, cA]
  apply sum_congr rfl
  intro k a
  congr 1
  rw [show (k : ℝ) * (2 * (π - θ)) =
      (k : ℝ) * (2 * π) - (k : ℝ) * (2 * θ) by ring,
    Real.cos_nat_mul_two_pi_sub]
@[simp] lemma cE (t : ℕ) (θ : ℝ) :
    cx t (θ - π) = cx t θ := by
  rw [show θ - π = -(π - θ) by ring, cC,
    cD]

def aA (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ a : ℝ, ∃ j : ℕ, j < 7 ∧
    ∀ x ∈ Icc (a + (j : ℝ) * b) (a + ((j : ℝ) + 1) * b),
    b ^ 3 / 128 ≤ |f x|
lemma dE (f : ℝ → ℝ) (b : ℝ) (n : 0 < b)
    (d : b < (1 : ℝ) / 2048) (hf : ContDiff ℝ 4 f)
    (g : ∀ x, ∃ k : Fin 4, 1 / 4 ≤ |iteratedDeriv k f x|)
    (l : ∀ r ≤ 4, ∀ x, |iteratedDeriv r f x| ≤ 18) : aA f b := by
  intro a; by_contra hnone; push Not at hnone
  let s : Fin 7 → ℝ := fun j ↦ choose (hnone j.1 j.isLt)
  have z (j : Fin 7) : s j ∈ Icc (a + (j : ℕ) * b) (a + ((j : ℕ) + 1) * b) := (choose_spec (hnone j.1 j.isLt)).1
  have ss (j : Fin 7) : |f (s j)| < b ^ 3 / 128 := (choose_spec (hnone j.1 j.isLt)).2
  obtain ⟨k, w⟩ := g (s 0)
  by_cases hk0 : (k : ℕ) = 0
  · simp only [hk0, iteratedDeriv_zero] at w
    have : b ^ 3 < 1 := pow_lt_one₀ n.le (by linarith) (by norm_num)
    linarith [ss 0]
  · let m : Fin ((k : ℕ) + 1) → ℝ := fun i ↦ s ⟨2 * i.1, by omega⟩
    have u (i : Fin ((k : ℕ) + 1)) : m i ∈ Icc (a + (2 * (i : ℕ)) * b) (a + (2 * (i : ℕ) + 1) * b) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using z ⟨2 * i.1, by omega⟩
    have q (i j : Fin ((k : ℕ) + 1)) (h : i < j) : m i + b ≤ m j := by
      have : (2 * (i : ℕ) + 2 : ℝ) ≤ 2 * (j : ℕ) := by exact_mod_cast (show 2 * i.1 + 2 ≤ 2 * j.1 by omega)
      nlinarith [(u i).2, (u j).1]
    have c : StrictMono m := fun i j h ↦ by linarith [q i j h]
    have t : ∀ i j, i ≠ j → b ≤ |m i - m j| := fun i j h ↦ by
      rcases lt_or_gt_of_ne h with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (c h).le)]; linarith [q i j h]
      · rw [iF (sub_nonneg.mpr (c h).le)]; linarith [q j i h]
    have p (i : Fin ((k : ℕ) + 1)) : |m i - s 0| ≤ 7 * b := by
      have v := z 0; norm_num at v
      have y : s 0 ≤ m i := by
        by_cases hi : i.1 = 0
        · exact le_of_eq (congrArg s (Fin.ext (by simp [hi])))
        · have : (1 : ℝ) ≤ 2 * (i : ℕ) := by exact_mod_cast (show 1 ≤ 2 * i.1 by omega)
          nlinarith [v.2, (u i).1]
      have : (2 * (i : ℕ) + 1 : ℝ) ≤ 7 := by exact_mod_cast (show 2 * i.1 + 1 ≤ 7 by have := i.isLt; have := k.isLt; omega)
      rw [iF (sub_nonneg.mpr y)]; nlinarith [(u i).2, v.1]
    have hq := aa.dI k.1 (by omega) (by omega) f m (s 0) b
      (hf.of_le (by exact_mod_cast (by omega : k.1 + 1 ≤ 4))) c n d t p
      (fun i ↦ (ss ⟨2 * i.1, by have := i.isLt; have := k.isLt; omega⟩).le) (fun x ↦ l (k.1 + 1) (by omega) x)
    linarith
def ao (n t : ℕ) (γ : ℝ) (i : ℕ) : Prop :=
  ∃ θ ∈ dq n i,
    |cx t θ| < gI n γ

instance instDecidablePredBadCell (n t : ℕ) (γ : ℝ) :
    DecidablePred (ao n t γ) := decPred _

def c5 (n t : ℕ) (γ : ℝ) : Finset (ℕ × ℕ) :=
  @ea (2 * n) (ao n t γ)
    (decPred _)

@[simp] lemma eg {n t : ℕ} {γ : ℝ} {a b : ℕ} :
    (a, b) ∈ c5 n t γ ↔
      aK (2 * n) (ao n t γ) a b := by
  classical
  exact em

def fS (n : ℕ) (I : ℕ × ℕ) : aQ :=
  (dr n I.1,
    dr n (I.2 + 1))

def dg (n t : ℕ) (γ : ℝ) : Finset (ℕ × ℕ) :=
  (c5 n t γ).filter fun I ↦ 2 * (I.2 + 1) ≤ n

def dd (n t : ℕ) (γ : ℝ) :
    Finset aQ :=
  (dg n t γ).image (fS n)

@[simp] lemma ej {n t : ℕ} {γ : ℝ} {I : ℕ × ℕ} :
    I ∈ dg n t γ ↔
      I ∈ c5 n t γ ∧ 2 * (I.2 + 1) ≤ n := by
  classical
  simp [dg]

lemma fT {n : ℕ} (k : 0 < n) :
    Injective (fS n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [fS, Prod.mk.injEq] at h
  have f := du k
  have j : a = c := f.injective h.1
  have g : b + 1 = d + 1 := f.injective h.2
  simp only [Prod.mk.injEq]
  exact ⟨j, Nat.succ.inj g⟩
lemma bq {n t : ℕ} {γ : ℝ} (a : 0 < n) :
    (dd n t γ).card =
      (dg n t γ).card := by
  classical
  exact Finset.card_image_of_injective _ (fT a)
def aS (n t : ℕ) (γ : ℝ) : Prop :=
  ∀ a, a + 7 ≤ 2 * n →
    ∃ j < 7, ¬ao n t γ (a + j)

lemma fY
    {n t : ℕ} {γ : ℝ} (d : aO n t γ)
    (k : aA (fun x ↦ (eQ t x).re)
      (2 * (cH t : ℝ) * π / n)) :
    aS n t γ := by
  intro a s
  let b : ℝ := 2 * (cH t : ℝ) * π / n
  obtain ⟨j, p, g⟩ := k (a * b)
  refine ⟨j, p, ?_⟩
  rintro ⟨θ, hθ, hsmall⟩
  let x : ℝ := 2 * cH t * θ
  have l : (0 : ℝ) < n := by exact_mod_cast d.i7
  have r : (0 : ℝ) < cH t := by
    exact_mod_cast (show 0 < cH t by simp [cH])
  have q : x ∈ Icc (a * b + (j : ℝ) * b)
      (a * b + ((j : ℝ) + 1) * b) := by
    rcases hθ with ⟨hθL, hθR⟩
    simp only [dr] at hθL hθR
    dsimp [x, b]
    constructor <;> push_cast at * <;>
      (field_simp [ne_of_gt l] at hθL hθR ⊢; nlinarith [j1])
  have h : b ^ 3 / 128 ≤ |(eQ t x).re| := by
    simpa [b] using g x q
  have f : 0 ≤ sqrt (2 ^ (t + 1) : ℝ) := iI _
  have c : gI n γ ≤
      sqrt (2 ^ (t + 1) : ℝ) * |(eQ t x).re| := by
    calc
      gI n γ ≤
          sqrt (2 ^ (t + 1) : ℝ) * b ^ 3 / 128 := by
        simpa [b] using d.iz
      _ ≤ sqrt (2 ^ (t + 1) : ℝ) * |(eQ t x).re| := by
        have := iC h f
        nlinarith
  have m : |cx t θ| =
      sqrt (2 ^ (t + 1) : ℝ) * |(eQ t x).re| := by
    rw [cz]
    dsimp [x]
    rw [iT, iF f]
  rw [← m] at c
  exact (not_lt_of_ge c) hsmall
lemma c3 {n t : ℕ} {γ : ℝ}
    (c : aS n t γ) {a b : ℕ}
    (f : (a, b) ∈ c5 n t γ) :
    b + 1 - a ≤ 6 := by
  classical
  rw [eg] at f
  by_contra hlong
  have h : a + 7 ≤ b + 1 := by omega
  have k : b < 2 * n := f.2.1
  have g : a + 7 ≤ 2 * n := by omega
  obtain ⟨j, l, d⟩ := c a g
  apply d
  exact f.2.2.1 (a + j) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
lemma c4 {n t : ℕ} {γ : ℝ}
    (k : 0 < n) (c : aS n t γ) {I : ℕ × ℕ}
    (j : I ∈ c5 n t γ) :
    dr n (I.2 + 1) -
        dr n I.1 ≤ 6 * π / n := by
  rcases I with ⟨a, b⟩
  have f := c3 c j
  simp only [dr]
  have g : (0 : ℝ) < n := by exact_mod_cast k
  have h : a ≤ b + 1 := by
    rw [eg] at j
    exact j.1.trans (Nat.le_succ b)
  have d : ((b + 1 - a : ℕ) : ℝ) ≤ 6 := by exact_mod_cast f
  rw [Nat.cast_sub h] at d
  rw [← sub_div]
  apply (div_le_div_iff_of_pos_right g).2
  nlinarith [j1]
lemma c6 {n t : ℕ} {γ : ℝ} {a b c d : ℕ}
    (h₁ : (a, b) ∈ c5 n t γ)
    (h₂ : (c, d) ∈ c5 n t γ)
    (k : b < c) : b + 2 ≤ c := by
  classical
  rw [eg] at h₁ h₂
  by_contra h
  have j : c = b + 1 := by omega
  have g : c < 2 * n := h₂.1.trans_lt h₂.2.1
  have f := h₂.2.2.1 c (Finset.mem_range.mpr g) le_rfl h₂.1
  rcases h₁.2.2.2.2 with hright | hgood
  · rw [j, hright] at g
    omega
  · exact hgood (by simpa [j] using f)
structure ax (n t : ℕ) (γ : ℝ) : Prop where
  ij : Set.Pairwise
    (↑(dd n t γ) :
      Set aQ)
    (fun I J ↦ ∀ x ∈ Icc I.1 I.2, ∀ y ∈ Icc J.1 J.2,
      π / n ≤ |x - y|)
  h7 : ∀ I ∈ dd n t γ,
    100 * π / n ≤ I.1 ∧
      I.2 ≤ π / 2 - 100 * π / n

def gu
    {n t : ℕ} {γ : ℝ} (h : 0 < n)
    (f : aS n t γ)
    (d : ax n t γ) :
    aH n where
  base := dd n t γ
  ib := by
    intro I hI
    classical
    obtain ⟨J, c, rfl⟩ := Finset.mem_image.mp hI
    rw [ej] at c
    rcases J with ⟨a, b⟩
    simp only [fS]
    apply dt h
    rw [eg] at c
    exact le_succ_of_le c.1.1
  iA := by
    intro I hI
    classical
    obtain ⟨J, c, rfl⟩ := Finset.mem_image.mp hI
    rw [ej] at c
    rcases J with ⟨a, b⟩
    simp only [fS]
    apply du h
    rw [eg] at c
    exact Nat.lt_succ_of_le c.1.1
  io := by
    intro I hI
    classical
    obtain ⟨J, c, rfl⟩ := Finset.mem_image.mp hI
    rw [ej] at c
    rcases J with ⟨a, b⟩
    simp only [fS]
    constructor
    · exact iL (iK (Nat.cast_nonneg _) pi_pos.le)
        (Nat.cast_nonneg _)
    · have j : (0 : ℝ) < n := by exact_mod_cast h
      have g : (2 * (b + 1) : ℝ) ≤ n := by exact_mod_cast c.2
      simp only [dr]
      norm_num [Nat.cast_add]
      apply (iN j).2
      have k := iD g pi_pos.le
      nlinarith
  ip := by
    intro I hI
    classical
    obtain ⟨J, c, rfl⟩ := Finset.mem_image.mp hI
    rcases J with ⟨a, b⟩
    exact ⟨a, b + 1, by simp [fS, dr],
      by simp [fS, dr]⟩
  iB := by
    intro I hI
    classical
    obtain ⟨J, c, rfl⟩ := Finset.mem_image.mp hI
    rw [ej] at c
    simpa only [fS] using c4 h f c.1
  ij := d.ij
  h7 := d.h7
def aC {n : ℕ} (F : aH n)
    (θ : ℝ) : Prop :=
  ∃ I ∈ F.base, aG I θ

lemma e8
    {n t : ℕ} {γ : ℝ} (F : aH n)
    (b : ∀ θ ∈ Icc 0 (π / 2),
      ¬aC F θ →
        gI n γ ≤ |cx t θ|) :
    ∀ θ ∈ Icc (-π / 2) (3 * π / 2),
      ¬aI F θ →
        gI n γ ≤ |cx t θ| := by
  intro θ hθ hout
  rcases hθ with ⟨hθLower, hθUpper⟩
  by_cases h0 : θ ≤ 0
  · have c : -θ ∈ Icc 0 (π / 2) := by
      constructor <;> linarith
    have a : ¬aC F (-θ) := by
      rintro ⟨I, hI, hmem⟩
      exact hout ⟨I, hI, Or.inr (Or.inl hmem)⟩
    simpa using b (-θ) c a
  · have hθ0 : 0 ≤ θ := le_of_not_ge h0
    by_cases d : θ ≤ π / 2
    · exact b θ ⟨hθ0, d⟩ fun a ↦ by
        rcases a with ⟨I, hI, hmem⟩
        exact hout ⟨I, hI, Or.inl hmem⟩
    · have d' : π / 2 ≤ θ := le_of_not_ge d
      by_cases f : θ ≤ π
      · have c : π - θ ∈ Icc 0 (π / 2) := by
          constructor <;> linarith
        have a : ¬aC F (π - θ) := by
          rintro ⟨I, hI, hmem⟩
          exact hout ⟨I, hI, Or.inr (Or.inr (Or.inl hmem))⟩
        simpa using b (π - θ) c a
      · have f' : π ≤ θ := le_of_not_ge f
        have c : θ - π ∈ Icc 0 (π / 2) := by
          constructor <;> linarith
        have a : ¬aC F (θ - π) := by
          rintro ⟨I, hI, hmem⟩
          exact hout ⟨I, hI, Or.inr (Or.inr (Or.inr hmem))⟩
        simpa using b (θ - π) c a
lemma gr
    {n t : ℕ} {γ : ℝ} (c : 0 < n)
    (a : aS n t γ)
    (b : ax n t γ) :
    (gu c a b).base.card =
      (dg n t γ).card :=
  bq c
end

end a4

end

section

namespace a4


section

lemma dC (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ gU (c * y))
      ((c : ℂ) * Complex.I * gU (c * x)) x := by
  have a : HasDerivAt (fun y : ℝ ↦ ((c : ℂ) * Complex.I) * (y : ℂ))
      ((c : ℂ) * Complex.I) x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).const_mul
      ((c : ℂ) * Complex.I)
  simpa only [gU, Complex.ofReal_mul, mul_assoc, mul_comm, mul_left_comm] using
    a.cexp
lemma dB (a : Polynomial ℂ) (r t : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (fH t : ℂ) * (Complex.I / (cH t : ℝ)) ^ r *
        ((ck^[r]) a).eval (gU (y / cH t)))
      ((fH t : ℂ) * (Complex.I / (cH t : ℝ)) ^ (r + 1) *
        ((ck^[r + 1]) a).eval (gU (x / cH t))) x := by
  have d : (cH t : ℝ) ≠ 0 := by exact_mod_cast (show 0 < cH t by simp [cH]).ne'
  have c : HasDerivAt (fun y : ℝ ↦ gU (y / cH t)) ((Complex.I / (cH t : ℝ)) * gU (x / cH t)) x := by
    convert dC (1 / cH t) x using 1
    · funext y; congr 1; field_simp
    · push_cast; field_simp
  have b := (((ck^[r]) a).hasDerivAt (gU (x / cH t))).comp x c
  exact (b.const_mul ((fH t : ℂ) * (Complex.I / (cH t : ℝ)) ^ r)).congr_deriv
    (by rw [iterate_succ_apply', co, pow_succ]; ring)
lemma dz (r t : ℕ) (x : ℝ) : HasDerivAt (fW r t) (fW (r + 1) t x) x :=
  dB (fJ t) r t x

lemma dA (r t : ℕ) (x : ℝ) : HasDerivAt (fX r t) (fX (r + 1) t x) x :=
  dB (fM t) r t x

lemma bU (c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ gU (c * x)) := by
  have b : ContDiff ℝ ⊤ (fun x : ℝ ↦ c * x) := contDiff_const.mul contDiff_id
  have a : ContDiff ℝ ⊤ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp b
  unfold gU
  exact (a.mul contDiff_const).cexp
lemma bS (r t : ℕ) :
    ContDiff ℝ ⊤ (fW r t) := by
  let p := (ck^[r]) (fJ t)
  have a : ContDiff ℝ ⊤ (fun z : ℂ ↦ p.eval z) :=
    p.differentiable.contDiff.restrict_scalars ℝ
  have b : ContDiff ℝ ⊤ (fun x : ℝ ↦ gU (x / cH t)) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      bU ((cH t : ℝ)⁻¹)
  unfold fW
  exact contDiff_const.mul (a.comp b)
lemma bT (r t : ℕ) :
    ContDiff ℝ ⊤ (fX r t) := by
  let p := (ck^[r]) (fM t)
  have a : ContDiff ℝ ⊤ (fun z : ℂ ↦ p.eval z) :=
    p.differentiable.contDiff.restrict_scalars ℝ
  have b : ContDiff ℝ ⊤ (fun x : ℝ ↦ gU (x / cH t)) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      bU ((cH t : ℝ)⁻¹)
  unfold fX
  exact contDiff_const.mul (a.comp b)
lemma e0 (q r t : ℕ) :
    iteratedDeriv q (fW r t) =
      fW (r + q) t := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simpa [Nat.add_assoc] using (dz (r + q) t x).deriv

lemma e1 (q r t : ℕ) :
    iteratedDeriv q (fX r t) =
      fX (r + q) t := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simpa [Nat.add_assoc] using (dA (r + q) t x).deriv

lemma e2 (q : ℕ) (c : ℝ) :
    iteratedDeriv q (fun x : ℝ ↦ gU (c * x)) =
      fun x ↦ ((c : ℂ) * Complex.I) ^ q * gU (c * x) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simpa only [pow_succ, mul_assoc] using
        (dC c x).const_mul (((c : ℂ) * Complex.I) ^ q) |>.deriv

def eS (r t : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ range (r + 1), (r.choose i : ℂ) * (Complex.I ^ i * gU x) * fW (r - i) t x +
    ∑ i ∈ range (r + 1), (r.choose i : ℂ) * (((2 : ℂ) * Complex.I) ^ i * gU (2 * x)) * fX (r - i) t x

lemma bR (t : ℕ) : ContDiff ℝ ⊤ (fun x ↦ (eQ t x).re) :=
  reCLM.contDiff.comp (by simpa only [eQ, one_mul] using
    ((bU 1).mul (bS 0 t)).add ((bU 2).mul (bT 0 t)))

lemma eI (m r t : ℕ) (x : ℝ) :
    ‖∑ i ∈ range m, (r.choose i : ℂ) * (Complex.I ^ i * gU x) * fW (r - i) t x +
      ∑ i ∈ range m, (r.choose i : ℂ) * (((2 : ℂ) * Complex.I) ^ i * gU (2 * x)) * fX (r - i) t x‖ ≤
      ∑ i ∈ range m, (r.choose i : ℝ) * (1 / 2 ^ 10 : ℝ) ^ (r - i) +
      ∑ i ∈ range m, (r.choose i : ℝ) * 2 ^ i * (1 / 2 ^ 10 : ℝ) ^ (r - i) :=
  (norm_add_le _ _).trans <| add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
      simp only [norm_mul, norm_pow, norm_I, one_pow, eN, mul_one, norm_natCast]
      exact iC (eL (r - i) t x) (by positivity)))
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
      simp only [norm_mul, norm_pow, norm_I, eN, mul_one, norm_natCast, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      exact iC (eM (r - i) t x) (by positivity)))

lemma dZ (r t : ℕ) (x : ℝ) :
    iteratedDeriv r (fun y ↦ (eQ t y).re) x = (eS r t x).re := by
  have a : ContDiff ℝ ⊤ (fun y : ℝ ↦ gU y) := by simpa only [one_mul] using bU 1
  have b : ContDiff ℝ ⊤ (fun y : ℝ ↦ gU (2 * y)) := bU 2
  have g : ContDiff ℝ ⊤ (eQ t) := by
    unfold eQ; exact (a.mul (bS 0 t)).add (b.mul (bT 0 t))
  have d : ∀ k, iteratedDeriv k (fun y ↦ (eQ t y).re) = fun y ↦ (iteratedDeriv k (eQ t) y).re := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]; funext y
      have f := (g.differentiable_iteratedDeriv k (by simp) y).hasDerivAt
      exact (by simpa using (hasDerivAt_const y reCLM).clm_apply f : HasDerivAt (fun z ↦ (iteratedDeriv k (eQ t) z).re) _ y).deriv
  rw [congrFun (d r) x]; congr 1
  have c (i : ℕ) : iteratedDeriv i (fun y : ℝ ↦ gU y) x = Complex.I ^ i * gU x := by
    have h := congrFun (e2 i 1) x; norm_num at h; exact h
  unfold eQ eS
  change iteratedDeriv r ((fun y ↦ gU y * fW 0 t y) + fun y ↦ gU (2 * y) * fX 0 t y) x = _
  rw [iteratedDeriv_add ((a.mul (bS 0 t)).contDiffAt.of_le (by simp))
    ((b.mul (bT 0 t)).contDiffAt.of_le (by simp))]
  congr 1
  · change iteratedDeriv r ((fun y ↦ gU y) * fW 0 t) x = _
    rw [iteratedDeriv_mul (a.contDiffAt.of_le (by simp)) ((bS 0 t).contDiffAt.of_le (by simp))]
    simp_rw [c, congrFun (e0 _ _ _) x, Nat.zero_add]
  · change iteratedDeriv r ((fun y ↦ gU (2 * y)) * fX 0 t) x = _
    rw [iteratedDeriv_mul (b.contDiffAt.of_le (by simp)) ((bT 0 t).contDiffAt.of_le (by simp))]
    simp_rw [congrFun (e2 _ 2) x, congrFun (e1 _ _ _) x]; norm_num
lemma aY (r : ℕ) (a : r ≤ 4) (t : ℕ) (x : ℝ) :
    |iteratedDeriv r (fun y ↦ (eQ t y).re) x| ≤ 18 := by
  rw [dZ]
  refine (abs_re_le_norm _).trans ((eI (r + 1) r t x).trans ?_)
  interval_cases r <;> norm_num [sum_range_succ, Nat.choose]
lemma eV (t : ℕ) {c : ℝ} (d : 0 < c) (a : c < (1 : ℝ) / 2048) :
    aA (fun x ↦ (eQ t x).re) c :=
  dE _ c d a ((bR t).of_le (by simp))
    (fun x ↦ by
      have b := a3.cT (u := gU x) (v := gU (2 * x))
        (α := fW 0 t x) (beta := fX 0 t x) (eN x) (eN (2 * x))
        (eX t x) (fun k : Fin 4 ↦ eS k t x) fun k ↦ by
        have f : eS k t x - a3.e5 k (gU x * fW 0 t x)
            (gU (2 * x) * fX 0 t x) =
            ∑ i ∈ range k, ((k : ℕ).choose i : ℂ) * (Complex.I ^ i * gU x) * fW (k - i) t x +
            ∑ i ∈ range k, ((k : ℕ).choose i : ℂ) * (((2 : ℂ) * Complex.I) ^ i * gU (2 * x)) * fX (k - i) t x := by
          unfold eS a3.e5
          rw [sum_range_succ, sum_range_succ]; simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]; ring
        rw [f]; refine (eI k k t x).trans ?_
        have h := k.isLt; interval_cases (k : ℕ) <;> norm_num [sum_range_succ, Nat.choose]
      simpa only [dZ] using b)
    (fun r g x ↦ aY r g t x)
end
end a4

end

section
namespace a4

open Set

section

lemma eb {N a b c d : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad]
    (h₁ : aK N bad a b)
    (h₂ : aK N bad c d)
    (j : (a, b) ≠ (c, d)) :
    b < c ∨ d < a := by
  rcases lt_trichotomy a c with hac | hac | hca
  · left
    by_contra hbc
    have k : c ≤ b := Nat.le_of_not_gt hbc
    have n : 0 < c := by omega
    have g : c - 1 < N :=
      iH (sub_le c 1) (k.trans_lt h₁.2.1)
    have f : bad (c - 1) :=
      h₁.2.2.1 (c - 1) (Finset.mem_range.mpr g) (by omega) (by omega)
    rcases h₂.2.2.2.1 with hc0 | hgoodPred
    · omega
    · exact hgoodPred f
  · exact False.elim (j (h₁.iu h₂ hac))
  · right
    by_contra hda
    have l : a ≤ d := Nat.le_of_not_gt hda
    have m : 0 < a := by omega
    have h : a - 1 < N :=
      iH (sub_le a 1) (l.trans_lt h₂.2.1)
    have f : bad (a - 1) :=
      h₂.2.2.1 (a - 1) (Finset.mem_range.mpr h) (by omega) (by omega)
    rcases h₁.2.2.2.1 with ha0 | hgoodPred
    · omega
    · exact hgoodPred f
lemma df
    {n t : ℕ} {γ : ℝ} (r : 0 < n) :
    Set.Pairwise
      (↑(dd n t γ) :
        Set aQ)
      (fun I J ↦ ∀ x ∈ Icc I.1 I.2, ∀ y ∈ Icc J.1 J.2,
        π / n ≤ |x - y|) := by
  classical
  intro I hI J hJ l x hx y hy
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp hJ
  have g : (a, b) ≠ (c, d) := by
    intro q
    apply l
    exact congrArg (fS n) q
  rw [ej] at hab hcd
  have h := eb
    (show aK (2 * n) (ao n t γ) a b by
      simpa only [eg] using hab.1)
    (show aK (2 * n) (ao n t γ) c d by
      simpa only [eg] using hcd.1)
    g
  simp only [fS, mem_Icc] at hx hy ⊢
  have f := dt r
  have p : (0 : ℝ) < n := by exact_mod_cast r
  have m : 0 < π / (n : ℝ) := iM j1 p
  rcases h with hbc | hda
  · have j : b + 2 ≤ c := c6 hab.1 hcd.1 hbc
    have k :
        dr n (b + 1) + π / n ≤
          dr n c := by
      rw [← dv]
      exact f j
    rw [abs_of_nonpos (by linarith [hx.2, hy.1])]
    linarith [hx.2, hy.1]
  · have j : d + 2 ≤ a := c6 hcd.1 hab.1 hda
    have k :
        dr n (d + 1) + π / n ≤
          dr n a := by
      rw [← dv]
      exact f j
    rw [iF (by linarith [hx.1, hy.2])]
    linarith [hx.1, hy.2]
lemma fR (k : ℕ) :
    (fJ (2 * k + 1)).eval 1 = (2 ^ (k + 1) : ℕ) ∧
    (fM (2 * k + 1)).eval 1 = 0 ∧
    (fJ (2 * k + 1)).eval (-1) = 0 ∧
    (fM (2 * k + 1)).eval (-1) = (2 ^ (k + 1) : ℕ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases ih with ⟨hP1, hQ1, hPm1, hQm1⟩
      have a : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [a, show (2 * k + 1) + 2 = ((2 * k + 1) + 1) + 1 by omega]
      rw [cq ((2 * k + 1) + 1) 1,
        cr ((2 * k + 1) + 1) 1,
        cq ((2 * k + 1) + 1) (-1),
        cr ((2 * k + 1) + 1) (-1)]
      rw [cq (2 * k + 1) 1,
        cr (2 * k + 1) 1,
        cq (2 * k + 1) (-1),
        cr (2 * k + 1) (-1)]
      rw [hP1, hQ1, hPm1, hQm1]
      norm_num [pow_succ]
      ring
lemma gq (k : ℕ) :
    sqrt (2 ^ ((2 * k + 1) + 1) : ℝ) = (2 ^ (k + 1) : ℕ) := by
  rw [show (2 * k + 1) + 1 = (k + 1) * 2 by omega, pow_mul]
  rw [sqrt_sq_eq_abs, iF]
  · norm_num
  · positivity

lemma eW {t : ℕ} (b : Odd t) :
    (eQ t 0).re = 1 := by
  obtain ⟨k, rfl⟩ := b
  rcases fR k with ⟨hP1, hQ1, _hPm1, _hQm1⟩
  have a : gU 0 = 1 := by simp [gU]
  simp only [eQ, fW, fX, pow_zero,
    one_mul, iterate_zero_apply, a, zero_div, fH]
  rw [hP1, hQ1, gq]
  norm_num
lemma gV (t : ℕ) :
    gU ((cH t : ℝ) * π) = 1 := by
  rw [show gU ((cH t : ℝ) * π) = gU π ^ cH t by
    simp only [gU, ← exp_nat_mul]
    congr 1
    push_cast
    ring]
  have a : gU π = -1 := by simp [gU]
  rw [a]
  rw [show cH t = 2 * 2 ^ (t + 9) by simp [cH, pow_succ']]
  rw [pow_mul]
  norm_num
lemma eT {t : ℕ} (c : Odd t) :
    (eQ t ((cH t : ℝ) * π)).re = 1 := by
  obtain ⟨k, rfl⟩ := c
  rcases fR k with ⟨_hP1, _hQ1, hPm1, hQm1⟩
  have b : (0 : ℝ) < cH (2 * k + 1) := by
    exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) ((2 * k + 1) + 10))
  have a :
      ((cH (2 * k + 1) : ℝ) * π) / cH (2 * k + 1) =
        π := by
    field_simp
  have hphase₁ := gV (2 * k + 1)
  have hphase₂ :
      gU (2 * ((cH (2 * k + 1) : ℝ) * π)) = 1 := by
    rw [show 2 * ((cH (2 * k + 1) : ℝ) * π) =
      (cH (2 * k + 1) : ℝ) * π +
        (cH (2 * k + 1) : ℝ) * π by ring]
    rw [show gU
        ((cH (2 * k + 1) : ℝ) * π +
          (cH (2 * k + 1) : ℝ) * π) =
        gU ((cH (2 * k + 1) : ℝ) * π) *
          gU ((cH (2 * k + 1) : ℝ) * π) by
      simp [gU, Complex.exp_add, add_mul]]
    rw [hphase₁]
    norm_num
  simp only [eQ, fW, fX, pow_zero,
    one_mul, iterate_zero_apply, hphase₁, hphase₂, a,
    show gU π = -1 by simp [gU], fH]
  rw [hPm1, hQm1, gq]
  norm_num
lemma gJ
    {n t : ℕ} {γ : ℝ} (a : aO n t γ) :
    gI n γ < sqrt (2 ^ (t + 1) : ℝ) / 2 := by
  have hγ0 : 0 ≤ γ := (a.i3).le
  have l : (0 : ℝ) ≤ n := by positivity
  have d : 0 ≤ gI n γ := by
    exact (gK a.i7 a.i3).le
  have g : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have c : (sqrt (2 ^ (t + 1) : ℝ)) ^ 2 = 2 ^ (t + 1) :=
    iJ (by positivity)
  have b :
      (gI n γ) ^ 2 =
        (1 / 2 ^ 16 : ℝ) * (γ ^ 7 * n) := by
    simp only [gI, c0, mul_pow]
    rw [iJ hγ0, iJ l]
    ring
  have hγOne : γ ≤ 1 :=
    a.i4.trans (by norm_num)
  have hγPow : γ ^ 6 ≤ 1 := by
    exact pow_le_one₀ hγ0 hγOne
  have h : fk t < 2 ^ (t + 12) := by
    have j : 0 < 2 ^ t := by positivity
    simp only [fk, pow_add]
    norm_num
    omega
  have f : (fk t : ℝ) < (2 : ℝ) ^ (t + 12) := by
    exact_mod_cast h
  have hγNum : γ ^ 7 * (n : ℝ) < (2 : ℝ) ^ (t + 12) := by
    calc
      γ ^ 7 * (n : ℝ) = γ ^ 6 * (γ * n) := by ring
      _ = γ ^ 6 * fk t := by rw [a.hX]
      _ ≤ 1 * fk t := by
        exact iD hγPow (by positivity)
      _ < (2 : ℝ) ^ (t + 12) := by simpa using f
  have k :
      (gI n γ) ^ 2 <
        (sqrt (2 ^ (t + 1) : ℝ) / 2) ^ 2 := by
    rw [b, div_pow, c]
    calc
      (1 / 2 ^ 16 : ℝ) * (γ ^ 7 * n) <
          (1 / 2 ^ 16 : ℝ) * 2 ^ (t + 12) := by gcongr
      _ < (2 ^ (t + 1) : ℝ) / 2 ^ 2 := by
        norm_num [pow_add]
        have m : (0 : ℝ) < 2 ^ t := by positivity
        nlinarith
  nlinarith
lemma eU
    {t : ℕ} {a x : ℝ}
    (g : (eQ t a).re = 1)
    (d : Differentiable ℝ (fun y ↦ (eQ t y).re))
    (c : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (eQ t z).re) y| ≤ 18)
    (j : 18 * |x - a| < 1 / 2) :
    1 / 2 < (eQ t x).re := by
  have b :
      |(eQ t x).re - (eQ t a).re| ≤
        18 * |x - a| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := fun y ↦ (eQ t y).re)
      (x := a) (y := x)
      (fun y _ ↦ d.differentiableAt)
      (fun y _ ↦ by
        simpa only [iZ, iteratedDeriv_succ', iteratedDeriv_zero]
          using c y)
      convex_univ (Set.mem_univ a) (Set.mem_univ x)
    simpa only [iZ, iS] using h
  rw [g] at b
  have := (abs_le.mp b).1
  linarith
lemma gQ
    {n t : ℕ} {γ : ℝ} (a : aO n t γ) :
    (2 * cH t : ℝ) / n < γ := by
  obtain ⟨k, h⟩ := a.ik
  have c : 0 < t := by omega
  have g : 1 < 2 ^ t := by
    exact one_lt_pow₀ (by norm_num) c.ne'
  have d : 2 * cH t < fk t := by
    rw [fk, gP]
    omega
  have b : (2 * cH t : ℝ) < γ * n := by
    rw [a.hX]
    exact_mod_cast d
  have f : (0 : ℝ) < n := by exact_mod_cast a.i7
  exact (div_lt_iff₀ f).2 b
lemma bo
    {n t : ℕ} {γ : ℝ} (a : aO n t γ)
    {C : ℝ} (c : 0 ≤ C) (d : C ≤ 101) :
    18 * C * π * ((2 * cH t : ℝ) / n) < 1 / 2 := by
  have b := gQ a
  have hγ0 := a.i3.le
  calc
    18 * C * π * ((2 * cH t : ℝ) / n) ≤
        18 * C * π * γ := by
      apply iC b.le
      positivity
    _ ≤ 18 * 101 * 4 * (1 / 2 ^ 40 : ℝ) := by
      gcongr
      · exact Real.pi_le_four
      · exact a.i4
    _ < 1 / 2 := by norm_num
lemma f0 {n t i : ℕ} {γ θ₀ : ℝ} (a : aO n t γ)
    (d : Differentiable ℝ (fun y ↦ (eQ t y).re))
    (c : ∀ y, |iteratedDeriv 1 (fun z ↦ (eQ t z).re) y| ≤ 18)
    (f : (eQ t (2 * cH t * θ₀)).re = 1)
    (b : ∀ θ ∈ dq n i, |θ - θ₀| ≤ 101 * π / n) : ¬ao n t γ i := by
  rintro ⟨θ, hθ, hsmall⟩
  have g : (0 : ℝ) ≤ 2 * cH t := by positivity
  have m : 18 * |2 * (cH t : ℝ) * θ - 2 * cH t * θ₀| < 1 / 2 := by
    rw [show 2 * (cH t : ℝ) * θ - 2 * cH t * θ₀ = (2 * cH t) * (θ - θ₀) by ring, iT, iF g]
    exact (iC (iC (b θ hθ) g) (by norm_num)).trans_lt
      ((by ring : 18 * (2 * (cH t : ℝ) * (101 * π / n)) = 18 * 101 * π * ((2 * cH t : ℝ) / n)).trans_lt
        (bo a (by norm_num) (by norm_num)))
  have j := eU f d c m
  have k : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have l := gJ a
  have h : gI n γ < cx t θ := by rw [cz]; nlinarith
  linarith [le_abs_self (cx t θ)]
lemma f1 {n t i : ℕ} {γ : ℝ} (a : aO n t γ)
    (c : Differentiable ℝ (fun y ↦ (eQ t y).re))
    (b : ∀ y, |iteratedDeriv 1 (fun z ↦ (eQ t z).re) y| ≤ 18) (hi : i < 100) : ¬ao n t γ i :=
  f0 (θ₀ := 0) a c b (by simpa using eW a.ik) fun θ hθ ↦ by
    have d : 0 ≤ θ := (by simp only [dr]; positivity : (0 : ℝ) ≤ dr n i).trans hθ.1
    have f : θ ≤ 100 * π / n := hθ.2.trans ((dt a.i7 (by omega : i + 1 ≤ 100)).trans_eq (by simp [dr]))
    rw [sub_zero, iF d]; have : (0 : ℝ) < π / n := iM j1 (by exact_mod_cast a.i7); linarith [show 101 * π / n = 100 * π / n + π / n by ring]
lemma f2 {n t i : ℕ} {γ : ℝ} (a : aO n t γ)
    (d : Differentiable ℝ (fun y ↦ (eQ t y).re))
    (c : ∀ y, |iteratedDeriv 1 (fun z ↦ (eQ t z).re) y| ≤ 18)
    (b : 2 * (i + 1) ≤ n) (g : ¬2 * (i + 1 + 100) ≤ n) : ¬ao n t γ i :=
  f0 (θ₀ := π / 2) a d c
    (by rw [show 2 * (cH t : ℝ) * (π / 2) = cH t * π by ring]; exact eT a.ik)
    fun θ hθ ↦ by
      have f : (0 : ℝ) < n := by exact_mod_cast a.i7
      have k : (2 : ℝ) * (i + 1) ≤ n := by exact_mod_cast b
      have l : (n : ℝ) < 2 * (i + 101) := by exact_mod_cast (by omega : n < 2 * (i + 101))
      have j : dr n (i + 1) ≤ π / 2 := by simp only [dr, Nat.cast_add, Nat.cast_one]; rw [iN f]; nlinarith [j1]
      have h : π / 2 - 101 * π / n ≤ dr n i := by simp only [dr]; rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ f]; nlinarith [j1]
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
lemma eZ {n t : ℕ} {γ : ℝ} (a : aO n t γ)
    (d : Differentiable ℝ (fun y ↦ (eQ t y).re))
    (b : ∀ y, |iteratedDeriv 1 (fun z ↦ (eQ t z).re) y| ≤ 18) : ¬ao n t γ (n / 2) :=
  f0 (θ₀ := π / 2) a d b
    (by rw [show 2 * (cH t : ℝ) * (π / 2) = cH t * π by ring]; exact eT a.ik)
    fun θ hθ ↦ by
      have c : (0 : ℝ) < n := by exact_mod_cast a.i7
      have h : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      have j : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast (by omega : n < 2 * (n / 2 + 1))
      have f : π / 2 - π / n ≤ dr n (n / 2) := by simp only [dr]; field_simp [c.ne']; nlinarith [j1]
      have g : dr n (n / 2 + 1) ≤ π / 2 + π / n := by simp only [dr, Nat.cast_add, Nat.cast_one]; field_simp [c.ne']; nlinarith [j1]
      have k : 0 < π / (n : ℝ) := iM j1 c
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, show 101 * π / n = 101 * (π / n) by ring]
lemma de
    {n t : ℕ} {γ : ℝ} (p : 0 < n)
    (h : ∀ i, i < 100 → ¬ao n t γ i)
    (d : ∀ i, 2 * (i + 1) ≤ n → ¬2 * (i + 1 + 100) ≤ n →
      ¬ao n t γ i) :
    ∀ I ∈ dd n t γ,
      100 * π / n ≤ I.1 ∧
        I.2 ≤ π / 2 - 100 * π / n := by
  classical
  intro I hI
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hI
  rw [ej] at hab
  have c :
      aK (2 * n) (ao n t γ) a b := by
    simpa only [eg] using hab.1
  have k : ao n t γ a :=
    c.2.2.1 a (Finset.mem_range.mpr (c.1.trans_lt c.2.1)) le_rfl c.1
  have g : ao n t γ b :=
    c.2.2.1 b (Finset.mem_range.mpr c.2.1) c.1 le_rfl
  have f : 100 ≤ a := by
    by_contra ha
    exact h a (by omega) k
  have j : 2 * (b + 1 + 100) ≤ n := by
    by_contra hb
    exact d b hab.2 hb g
  simp only [fS]
  constructor
  · rw [show 100 * π / (n : ℝ) =
        dr n 100 by
      simp [dr]]
    exact dt p f
  · have l : (0 : ℝ) < n := by exact_mod_cast p
    have m : (2 : ℝ) * (b + 1 + 100) ≤ n := by exact_mod_cast j
    simp only [dr, Nat.cast_add, Nat.cast_one]
    apply (iN l).2
    field_simp [l.ne']
    nlinarith [j1]
lemma dn
    {n t : ℕ} {γ : ℝ} (c : 0 < n)
    (b : ∀ i, i < 100 → ¬ao n t γ i)
    (a : ∀ i, 2 * (i + 1) ≤ n → ¬2 * (i + 1 + 100) ≤ n →
      ¬ao n t γ i) :
    ax n t γ where
  ij := df c
  h7 :=
    de c b a
lemma dp
    {n t : ℕ} {γ : ℝ} (a : aO n t γ) :
    ax n t γ := by
  have d : Differentiable ℝ (fun y ↦ (eQ t y).re) :=
    (bR t).differentiable (by norm_num)
  have b : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (eQ t z).re) y| ≤ 18 := by
    intro y
    exact aY 1 (by omega) t y
  apply dn a.i7
  · intro i hi
    exact f1 a d b hi
  · intro i c f
    exact f2 a d b c f
lemma e7 {n t : ℕ} {γ θ : ℝ} (c : aO n t γ)
    (hθ : θ ∈ Icc 0 (π / 2)) (g : |cx t θ| < gI n γ) :
    ∃ I ∈ dd n t γ, aG I θ := by
  classical
  have l := (bR t).differentiable (by norm_num)
  have h := fun y ↦ aY 1 (by omega) t y
  have r : (0 : ℝ) < n := by exact_mod_cast c.i7
  have p : π / 2 ≤ dr n (n / 2 + 1) := by
    have : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast (by omega : n < 2 * (n / 2 + 1))
    simp only [dr, Nat.cast_add, Nat.cast_one]; field_simp [r.ne']; nlinarith [j1]
  have d : ∃ k, θ ≤ dr n (k + 1) := ⟨n / 2, hθ.2.trans p⟩
  let i := Nat.find d
  have q : θ ≤ dr n (i + 1) := Nat.find_spec d
  have m : dr n i ≤ θ := by
    by_cases hi0 : i = 0
    · rw [hi0, dw]; exact hθ.1
    · have j := Nat.find_min d (show i - 1 < Nat.find d by dsimp [i]; omega)
      rw [show i - 1 + 1 = i by omega] at j; exact (iV j).le
  have s : i ≤ n / 2 := Nat.find_min' d (hθ.2.trans p)
  obtain ⟨⟨a, b⟩, hab, hai, hib⟩ := cW (bad := ao n t γ) (by have := c.i7; omega : i < 2 * n) ⟨θ, ⟨m, q⟩, g⟩
  have f : 2 * (b + 1) ≤ n := by
    by_contra hc
    exact eZ c l h
      ((eg.mp hab).2.2.1 (n / 2) (Finset.mem_range.mpr (by have := c.i7; omega)) (hai.trans s) (by omega))
  refine ⟨fS n (a, b), Finset.mem_image.mpr ⟨(a, b), ej.mpr ⟨hab, f⟩, rfl⟩, ?_⟩
  have u := dt c.i7
  exact ⟨(u hai).trans m, q.trans (u (by omega))⟩
end

end a4

end

section

namespace a4

open Filter

section

lemma fl (k : ℕ) :
    fk (2 * k + 1) + 1 = 4098 * 4 ^ k := by
  have a : 0 < 2 ^ ((2 * k + 1) + 11) := by positivity
  have b : 1 ≤ 2 ^ ((2 * k + 1) + 11) + 2 ^ (2 * k + 1) :=
    a.trans_le (Nat.le_add_right _ _)
  rw [fk, Nat.sub_add_cancel b]
  simp [pow_add, pow_mul]
  ring
lemma cL :
    ∀ᶠ n : ℕ in atTop, ∃ t γ, aO n t γ := by
  filter_upwards [j2 (2 ^ 40 * 4098)] with n hn
  have c : 0 < n := iG (by positivity) hn
  have j : (1 : ℝ) ≤ (n : ℝ) / (2 ^ 40 * 4098) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40 * 4098)]
    exact_mod_cast hn
  obtain ⟨k, f, d⟩ := exists_nat_pow_near j (by norm_num : (1 : ℝ) < 4)
  let t := 2 * k + 1
  let γ := (fk t : ℝ) / n
  refine ⟨t, γ, ?_⟩
  constructor
  · exact c
  · exact ⟨k, by simp [t]⟩
  · dsimp only [γ]
    field_simp
  · dsimp only [γ, t]
    have g : ((fk (2 * k + 1) : ℕ) : ℝ) + 1 =
        4098 * 4 ^ k := by
      exact_mod_cast fl k
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    have h : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have a : (n : ℝ) < (2 ^ 40 * 4098) * 4 ^ (k + 1) := by
      simpa [mul_comm] using (div_lt_iff₀
        (by positivity : (0 : ℝ) < 2 ^ 40 * 4098)).mp d
    rw [show (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 by rw [pow_succ]] at a
    norm_num at a ⊢
    nlinarith
  · dsimp only [γ, t]
    have g : ((fk (2 * k + 1) : ℕ) : ℝ) + 1 =
        4098 * 4 ^ k := by
      exact_mod_cast fl k
    rw [iN (by positivity : (0 : ℝ) < (n : ℝ))]
    have b : (2 ^ 40 * 4098 : ℝ) * 4 ^ k ≤ n := by
      simpa [mul_comm] using (le_div_iff₀
        (by positivity : (0 : ℝ) < 2 ^ 40 * 4098)).mp f
    norm_num at b ⊢
    nlinarith
end

end a4

end

section
namespace a4
open Set

def cu (t : ℕ) : Polynomial ℝ :=
  ∑ k ∈ (bY t).support, Polynomial.C ((bY t).coeff k).re * Polynomial.Chebyshev.T ℝ (k : ℤ)

lemma cv (t : ℕ) :
    (∀ x, (cu t).eval (cos (2 * x)) = cx t x) ∧
    (cu t).natDegree = fk t := by
  classical
  have a : fk t = 2 * cH t + (2 ^ t - 1) := by
    rw [fk, ← gP,
      Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.mpr (by positivity))]
  have g (k : ℕ) : ((bY t).coeff k).im = 0 := by
    by_cases f : k ∈ (bY t).support
    · rw [gC, eh] at f
      rcases f with ⟨j, b, rfl⟩ | ⟨j, b, rfl⟩
      · rw [bC t j b]; rcases bI b with h | h <;> simp [h]
      · rw [bD t j b]; rcases bM b with h | h <;> simp [h]
    · simp [Polynomial.notMem_support_iff.mp f]
  have c {k : ℕ} (f : k ∈ (bY t).support) : k ≤ fk t := by
    rw [gC, eh] at f
    rcases f with ⟨j, b, rfl⟩ | ⟨j, b, rfl⟩ <;> rw [a] <;> have := le_sub_one_of_lt b <;> omega
  have d : (cu t).natDegree ≤ fk t := by
    rw [cu]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k f ↦ natDegree_mul_le.trans (by simpa using c f)
  refine ⟨fun x ↦ ?_, natDegree_eq_of_le_of_coeff_ne_zero d ?_⟩
  · rw [cu, cx, eval_finsetSum, eval_eq_sum, sum_def]
    change (∑ k ∈ (bY t).support, (Polynomial.C ((bY t).coeff k).re * Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (cos (2 * x))) =
      reLm (∑ k ∈ (bY t).support, (bY t).coeff k * gU (2 * x) ^ k)
    rw [map_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
    have s : (gU (2 * x) ^ k).re = cos (k * (2 * x)) := by
      simpa only [add_re, ofReal_re, mul_re, ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero] using
        congrArg re (gY (2 * x) k)
    change ((bY t).coeff k).re * cos ((k : ℤ) * (2 * x)) = ((bY t).coeff k * gU (2 * x) ^ k).re
    rw [mul_re, g k, zero_mul, sub_zero, s, Int.cast_natCast]
  · let m := fk t
    have b : 2 ^ t - 1 < 2 ^ t := Nat.sub_lt (j4 t) (by norm_num)
    have n : m ∈ (bY t).support := by rw [show m = fk t from rfl, a, gC, eh]; right; exact ⟨2 ^ t - 1, b, rfl⟩
    have r : ((bY t).coeff m).re ≠ 0 := by
      rw [show m = fk t from rfl, a, bD t (2 ^ t - 1) b]; rcases bM b with h | h <;> simp [h]
    have q : (Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff m ≠ 0 := by
      have w : (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree = m := by simp
      have v := Polynomial.coeff_natDegree (p := Polynomial.Chebyshev.T ℝ (m : ℤ)); rw [w] at v
      rw [v, Polynomial.Chebyshev.leadingCoeff_T]; positivity
    change (cu t).coeff m ≠ 0
    rw [cu, Polynomial.finsetSum_coeff, sum_eq_single m]
    · rw [coeff_C_mul]; exact mul_ne_zero r q
    · intro k f u
      have l : (Polynomial.Chebyshev.T ℝ (k : ℤ)).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using lt_of_le_of_ne (c f) u)
      rw [coeff_C_mul, l, mul_zero]
    · intro h; exact (h n).elim
lemma br {n t : ℕ} {γ : ℝ} (hn : 0 < n) (q1 : 0 ≤ gI n γ)
    (q5 : gI n γ ≤ |cx t 0|) (qv : gI n γ ≤ |cx t (π / 2)|) :
    (dg n t γ).card ≤ fk t := by
  classical
  let m := fk t
  obtain ⟨hq, q4⟩ := cv t
  have u : (cu t).natDegree ≤ m := q4.le
  have qb (c : ℝ) : cu t - Polynomial.C c ≠ 0 := fun h ↦ by
    have := q4; rw [sub_eq_zero.mp h] at this; simp at this
    rw [fk, ← gP] at this
    have : 0 < cH t := j4 _; have : 0 < 2 ^ t := j4 _; omega
  have z : Continuous (cx t) := by unfold cx gU; fun_prop
  have qo (I : ↑(dg n t γ)) : ∃ v : ℝ × ℝ × ℝ,
      v.1 ∈ dq n I.1.1 ∧ |cx t v.1| < gI n γ ∧
      v.2.1 ∈ Icc (dr n I.1.1) v.1 ∧ |cx t v.2.1| = gI n γ ∧
      v.2.2 ∈ Icc v.1 (dr n (I.1.2 + 1)) ∧ |cx t v.2.2| = gI n γ := by
    have g := ej.mp I.2; have hI := eg.mp g.1
    obtain ⟨w, q7, qa⟩ := hI.2.2.1 I.1.1 (Finset.mem_range.mpr (hI.1.trans_lt hI.2.1)) le_rfl hI.1
    have qn : gI n γ ≤ |cx t (dr n I.1.1)| := by
      by_cases ha : I.1.1 = 0
      · simpa [ha, dw] using q5
      · exact le_of_not_gt fun k ↦ hI.2.2.2.1.resolve_left ha ⟨dr n I.1.1,
          ⟨dt hn (sub_le _ _), by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)]⟩, k⟩
    have qh : gI n γ ≤ |cx t (dr n (I.1.2 + 1))| := by
      by_cases heq : 2 * (I.1.2 + 1) = n
      · have q9 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have qp : dr n (I.1.2 + 1) = π / 2 := by
          rw [dr, div_eq_iff q9, show (n : ℝ) = 2 * (I.1.2 + 1 : ℕ) by exact_mod_cast heq.symm]; ring
        rwa [qp]
      · have l : I.1.2 + 1 ≠ 2 * n := by omega
        exact le_of_not_gt fun k ↦ hI.2.2.2.2.resolve_left l ⟨dr n (I.1.2 + 1), ⟨le_rfl, dt hn (Nat.le_succ _)⟩, k⟩
    obtain ⟨xL, qi, qk⟩ := cP z q7.1 (Or.inr ⟨qa, qn⟩)
    obtain ⟨xR, qd, qg⟩ := cP z (q7.2.trans (dt hn (Nat.add_le_add_right hI.1 1))) (Or.inl ⟨qa, qh⟩)
    exact ⟨(w, xL, xR), q7, qa, qi, qk, qd, qg⟩
  let cw (I : ↑(dg n t γ)) := choose (qo I)
  have qm (I : ↑(dg n t γ)) := choose_spec (qo I)
  let q : ↑(dg n t γ) × Fin 2 → ℝ := fun p ↦ if (p.2 : ℕ) = 0 then (cw p.1).2.1 else (cw p.1).2.2
  have y (p : ↑(dg n t γ) × Fin 2) :
      dr n p.1.1.1 ≤ q p ∧ q p ≤ dr n (p.1.1.2 + 1) ∧ |cx t (q p)| = gI n γ := by
    have d := qm p.1; have hI := eg.mp (ej.mp p.1.2).1
    dsimp [q]; split_ifs
    · exact ⟨d.2.2.1.1, d.2.2.1.2.trans (d.1.2.trans (dt hn (Nat.add_le_add_right hI.1 1))), d.2.2.2.1⟩
    · exact ⟨d.1.1.trans d.2.2.2.2.1.1, d.2.2.2.2.1.2, d.2.2.2.2.2⟩
  have q0 : Injective q := by
    rintro ⟨I, i⟩ ⟨J, j⟩ hij
    have q3 : ∀ (A B : ↑(dg n t γ)) (a b : Fin 2), A.1.1 < B.1.1 → q (A, a) = q (B, b) → False := by
      rintro ⟨⟨a1, a2⟩, hAq⟩ ⟨⟨b1, b2⟩, hBq⟩ a b k heq; dsimp at k
      have hA := (ej.mp hAq).1; have hB := (ej.mp hBq).1
      have qt : a2 < b1 := by
        by_contra hnot; have q8 := eg.mp hA; have qs := eg.mp hB
        have z4 := q8.1; have z1 := q8.2.1
        exact qs.2.2.2.1.resolve_left (by omega) (q8.2.2.1 (b1 - 1) (Finset.mem_range.mpr (by omega)) (by omega) (by omega))
      have qf : a2 + 1 < b1 := by have := c6 hA hB qt; omega
      have hA' := y (⟨(a1, a2), hAq⟩, a); rw [heq] at hA'
      linarith [du hn qf, (y (⟨(b1, b2), hBq⟩, b)).1]
    have z5 : I = J := Subtype.ext <| by
      rcases lt_trichotomy I.1.1 J.1.1 with h | h | h
      · exact (q3 I J i j h hij).elim
      · exact aK.iu (eg.mp (ej.mp I.2).1)
          (eg.mp (ej.mp J.2).1) h
      · exact (q3 J I j i h hij.symm).elim
    subst J; congr 1; by_contra qb
    have d := qm I
    have ql : (cw I).2.1 < (cw I).1 := d.2.2.1.2.lt_of_ne fun h ↦ by have s := d.2.2.2.1; rw [h] at s; exact d.2.1.ne s
    have qe : (cw I).1 < (cw I).2.2 := d.2.2.2.2.1.1.lt_of_ne fun h ↦ by have s := d.2.2.2.2.2; rw [← h] at s; exact d.2.1.ne s
    have k := ql.trans qe
    rcases show ((i : ℕ) = 0 ∧ (j : ℕ) ≠ 0) ∨ ((i : ℕ) ≠ 0 ∧ (j : ℕ) = 0) by omega with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simp only [q, if_pos hi, if_neg hj] at hij; exact k.ne hij
    · simp only [q, if_neg hi, if_pos hj] at hij; exact k.ne hij.symm
  let roots : Finset ℝ := (cu t - Polynomial.C (gI n γ)).roots.toFinset ∪ (cu t - Polynomial.C (-gI n γ)).roots.toFinset
  let f : ↑(dg n t γ) × Fin 2 → ↑roots := fun p ↦ ⟨cos (2 * q p), by
    have s := (y p).2.2; rw [← hq, abs_eq q1] at s; rw [Finset.mem_union]
    rcases s with s | s
    · left; rw [Multiset.mem_toFinset, mem_roots (qb _), Polynomial.IsRoot.def]; simp [s]
    · right; rw [Multiset.mem_toFinset, mem_roots (qb _), Polynomial.IsRoot.def]; simp [s]⟩
  have hf : Injective f := fun p r qu ↦ q0 <| by
    have g (x : ↑(dg n t γ) × Fin 2) : q x ∈ Icc 0 (π / 2) := by
      have q9 : (0 : ℝ) < n := by exact_mod_cast hn
      have qr : (2 : ℝ) * ((x.1.1.2 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (ej.mp x.1.2).2
      exact ⟨(by simp only [dr]; positivity : (0 : ℝ) ≤ dr n x.1.1.1).trans (y x).1,
        (y x).2.1.trans (by simp only [dr]; rw [iN q9]; nlinarith [j1])⟩
    have := Real.injOn_cos (x₁ := 2 * q p) (x₂ := 2 * q r) ⟨by linarith [(g p).1], by linarith [(g p).2]⟩
      ⟨by linarith [(g r).1], by linarith [(g r).2]⟩ (Subtype.ext_iff.mp qu)
    linarith
  have qj (c : ℝ) : (cu t - Polynomial.C c).roots.toFinset.card ≤ m :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le u (by simp))))
  have z3 : roots.card ≤ 2 * m := (Finset.card_union_le _ _).trans (by have := qj (gI n γ); have := qj (-gI n γ); omega)
  have h2 := (Fintype.card_le_of_injective f hf).trans_eq (card_coe _)
  simp only [Fintype.card_prod, card_coe, Fintype.card_fin] at h2; omega
end a4
end

section
open Filter

def aL (a : ℂ) : Prop := a = 1 ∨ a = -1
def aJ (n : ℕ) (p : Polynomial ℂ) : Prop := p.degree = n ∧ ∀ i ≤ n, aL (p.coeff i)
def fh (n : ℕ) (a : Fin (n + 1) → ℂ) : Polynomial ℂ := ∑ i : Fin (n + 1), monomial (i : ℕ) (a i)

lemma cp (n : ℕ) (a : Fin (n + 1) → ℂ) (z : ℂ) : (fh n a).eval z = ∑ i, a i * z ^ (i : ℕ) := by
  classical
  simpa [fh] using eval_finsetSum (univ : Finset (Fin (n + 1))) (fun i : Fin (n + 1) ↦ monomial (i : ℕ) (a i)) z

def ay (δ Δ : ℝ) (n : ℕ) (p : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → δ * sqrt n ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ Δ * sqrt n

def aF (θ : ℝ) : Prop := θ ∈ Set.Icc (-π / 2) (3 * π / 2)

structure aq (n : ℕ) where
  coeff : Fin (4 * n + 1) → ℂ
  hG : ∀ j, aL (coeff j)
  cosine : ℝ → ℝ
  evenSine : ℝ → ℝ
  i8 : ℝ → ℝ
  hV : ℝ → Prop
  eval_eq : ∀ θ, (fh (4 * n) coeff).eval (gU θ) =
    gU θ ^ (2 * n) * bl (cosine θ) (evenSine θ) (i8 θ)
  hU : ∀ θ, |cosine θ| ≤ sqrt n
  hZ : ∀ θ, |evenSine θ| ≤ 6 * sqrt n
  ia : ∀ θ, |i8 θ| ≤ 2 ^ 10 * sqrt n
  hO : ∀ θ, aF θ → ¬hV θ → (1 / 2 ^ 160 : ℝ) * sqrt n + 1 ≤ 2 * |cosine θ|
  i9 : ∀ θ, aF θ → hV θ → 10 * sqrt n ≤ |i8 θ|

def av : Prop := ∀ᶠ n : ℕ in atTop, Nonempty (aq n)

lemma cM (g : av) :
    ∀ᶠ d : ℕ in atTop, ∃ p : Polynomial ℂ, aJ d p ∧ ay (1 / 2 ^ 163) (2 ^ 13) d p := by
  rw [av, eventually_atTop] at g
  obtain ⟨N, hN⟩ := g
  have l : ∀ᶠ d : ℕ in atTop, 3 ≤ (1 / 2 ^ 163 : ℝ) * sqrt d :=
    (Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) (j2 3)
  filter_upwards [j2 (4 * max N 1), l] with d hd habsorb
  classical
  let n := d / 4; let r := d % 4
  have x : 1 ≤ n := by omega
  have q1 : 4 * n + r = d := by omega
  obtain ⟨A⟩ := hN n (by omega)
  let q := fh (4 * n) A.coeff
  let f : Polynomial ℂ := ∑ j ∈ range r, monomial (4 * n + 1 + j) 1
  let p := q + f
  have v (i : ℕ) : q.coeff i = if h : i ≤ 4 * n then A.coeff ⟨i, Nat.lt_succ_iff.mpr h⟩ else 0 := by
    change lcoeff ℂ i (∑ j : Fin (4 * n + 1), monomial (j : ℕ) (A.coeff j)) = _
    rw [map_sum]; simp only [lcoeff_apply, coeff_monomial]
    split_ifs with hi
    · rw [sum_eq_single ⟨i, Nat.lt_succ_iff.mpr hi⟩]
      · simp
      · intro j _ y; rw [if_neg fun h ↦ y (Fin.ext h)]
      · simp
    · exact sum_eq_zero fun j _ ↦ if_neg (ne_of_lt ((Nat.le_of_lt_succ j.isLt).trans_lt (Nat.lt_of_not_ge hi)))
  have u (i : ℕ) : f.coeff i = if 4 * n < i ∧ i ≤ d then 1 else 0 := by
    change lcoeff ℂ i (∑ j ∈ range r, monomial (4 * n + 1 + j) 1) = _
    rw [map_sum]; simp only [lcoeff_apply, coeff_monomial]
    split_ifs with hi
    · rw [sum_eq_single (i - (4 * n + 1))]
      · simp [show 4 * n + 1 + (i - (4 * n + 1)) = i by omega]
      · intro b _ hne; rw [if_neg fun h ↦ hne (by omega)]
      · simp [show i - (4 * n + 1) < r by omega]
    · exact sum_eq_zero fun j y ↦ if_neg fun h ↦ hi (by rw [j5] at y; omega)
  have t (i : ℕ) (hi : i ≤ d) : aL (p.coeff i) := by
    rw [show p.coeff i = q.coeff i + f.coeff i from coeff_add _ _ _, v, u]
    by_cases h4 : i ≤ 4 * n
    · rw [dif_pos h4, if_neg (by omega), add_zero]; exact A.hG _
    · rw [dif_neg h4, if_pos ⟨by omega, hi⟩, zero_add]; exact Or.inl rfl
  refine ⟨p, ⟨degree_eq_of_le_of_coeff_ne_zero ((degree_le_iff_coeff_zero p d).2 fun i hi ↦ ?_) ?_, t⟩, fun z hz ↦ ?_⟩
  · have q8 : d < i := by exact_mod_cast hi
    rw [show p.coeff i = q.coeff i + f.coeff i from coeff_add _ _ _, v, u, dif_neg (by omega), if_neg (by omega), add_zero]
  · rcases t d le_rfl with h | h <;> simp [h]
  · obtain ⟨θ, hθ, rfl⟩ : ∃ θ : ℝ, aF θ ∧ gU θ = z := by
      let a := z.arg
      have s : gU a = z := by
        simpa [gU, hz] using Complex.norm_mul_exp_arg_mul_I z
      by_cases ha : -π / 2 ≤ a
      · exact ⟨a, ⟨ha, by linarith [Complex.arg_le_pi z, j1]⟩, s⟩
      · refine ⟨a + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg z, j1], by linarith [iV ha]⟩, ?_⟩
        rw [← s]; unfold gU
        rw [show (((a + 2 * π : ℝ) : ℂ) * Complex.I) = (a : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have k : ‖q.eval (gU θ)‖ = ‖bl (A.cosine θ) (A.evenSine θ) (A.i8 θ)‖ := by
      rw [show q.eval (gU θ) = _ from A.eval_eq θ, norm_mul, norm_pow, eN, one_pow, one_mul]
    have w : (1 / 2 ^ 160 : ℝ) * sqrt n ≤ ‖q.eval (gU θ)‖ := by
      rw [k]; by_cases hd' : A.hV θ
      · have := cg (c := A.cosine θ) (A.hZ θ) (A.i9 θ hθ hd')
        norm_num at this ⊢; nlinarith [iI n]
      · have := gO (A.cosine θ) (A.evenSine θ) (A.i8 θ)
        have := A.hO θ hθ hd'; norm_num at *; linarith
    have m : ‖q.eval (gU θ)‖ ≤ 2 ^ 12 * sqrt n := by
      rw [k]; exact eC x (A.hU θ) (A.hZ θ) (A.ia θ)
    have q7 : ‖f.eval (gU θ)‖ ≤ r := by
      rw [show f.eval (gU θ) = ∑ j ∈ range r, gU θ ^ (4 * n + 1 + j) by simp [f, eval_finsetSum, eval_monomial]]
      exact (norm_sum_le _ _).trans (by simp [norm_pow])
    have q5 : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
    have q2 : sqrt n ≤ sqrt d := sqrt_le_sqrt (by exact_mod_cast (show n ≤ d by omega))
    have q4 : sqrt d ≤ 4 * sqrt n := by
      have h1 : sqrt d ≤ sqrt (16 * (n : ℝ)) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using sqrt_le_sqrt (by exact_mod_cast (show d ≤ 16 * n by omega))
      rw [sqrt_mul (by norm_num)] at h1; norm_num at h1; exact h1
    have qa : ‖p.eval (gU θ)‖ ≤ ‖q.eval (gU θ)‖ + r := by
      rw [show p.eval (gU θ) = q.eval (gU θ) + f.eval (gU θ) from eval_add]; linarith [norm_add_le (q.eval (gU θ)) (f.eval (gU θ))]
    have q3 : ‖q.eval (gU θ)‖ - r ≤ ‖p.eval (gU θ)‖ := by
      have := norm_sub_le (p.eval (gU θ)) (f.eval (gU θ))
      rw [show p.eval (gU θ) - f.eval (gU θ) = q.eval (gU θ) by simp [p]] at this; linarith
    have q9 : 3 ≤ sqrt d := by norm_num at habsorb; nlinarith [iI d]
    norm_num at w m habsorb ⊢; exact ⟨by nlinarith, by nlinarith⟩
end

section

namespace a4

open Filter Set

section

structure ar (n : ℕ) where
  t : ℕ
  γ : ℝ
  ii : aO n t γ
  i0 : aH n
  h8 : (i0.base.card : ℝ) ≤ γ * n
  upper : ∀ θ, |cx t θ| ≤ sqrt n
  lower : ∀ θ, aF θ →
    ¬aI i0 θ →
      c0 γ * sqrt n ≤ |cx t θ|

lemma fZ
    {n t : ℕ} {γ : ℝ} (a : aO n t γ) :
    aS n t γ := by
  apply fY a
  exact eV t a.eta_pos a.ix
lemma ch
    {n t : ℕ} {γ : ℝ} (a : aO n t γ) :
    gI n γ ≤ |cx t 0| ∧
      gI n γ ≤ |cx t (π / 2)| := by
  have c := gJ a
  have b : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  constructor
  · rw [cz]
    simp only [mul_zero]
    rw [eW a.ik]
    simp only [mul_one, abs_of_pos b]
    linarith
  · rw [cz]
    have d : 2 * (cH t : ℝ) * (π / 2) =
        (cH t : ℝ) * π := by ring
    rw [d, eT a.ik]
    simp only [mul_one, abs_of_pos b]
    linarith
lemma gs
    {n t : ℕ} {γ : ℝ} (a : aO n t γ)
    (b : aS n t γ)
    (c : ax n t γ) :
    ((gu a.i7 b c).base.card : ℝ) ≤
      γ * n := by
  have d := ch a
  have f := br a.i7
    (gK a.i7 a.i3).le d.1 d.2
  rw [gr a.i7 b c]
  have g : ((dg n t γ).card : ℝ) ≤
      fk t := by exact_mod_cast f
  rwa [a.hX]
def c2
    {n t : ℕ} {γ : ℝ} (a : aO n t γ) :
    ar n := by
  let b : aS n t γ :=
    fZ a
  let c : ax n t γ :=
    dp a
  let F : aH n :=
    gu a.i7 b c
  refine
    { t := t
      γ := γ
      ii := a
      i0 := F
      h8 := ?_
      upper := ?_
      lower := ?_ }
  · simpa only [F] using gs a b c
  · intro θ
    exact aU a.iw θ
  · intro θ hθ hout
    have f : ∀ x ∈ Icc 0 (π / 2),
        ¬aC F x → gI n γ ≤ |cx t x| := by
      intro x l h
      apply le_of_not_gt
      intro g
      apply h
      obtain ⟨I, k, j⟩ :=
        e7 a l g
      refine ⟨I, ?_, j⟩
      change I ∈ dd n t γ
      exact k
    have d := e8 F f θ
      (by simpa only [aF] using hθ) hout
    simpa only [gI] using d
lemma cK :
    ∀ᶠ n : ℕ in atTop, Nonempty (ar n) := by
  filter_upwards [cL] with n hparam
  obtain ⟨t, γ, hparam⟩ := hparam
  exact ⟨c2 hparam⟩

end

end a4

end

section

namespace ai


section

def dc (n N : ℕ) : ℝ :=
  14 * sqrt (log ((16 * n : ℕ) / (N : ℝ)))

lemma db
    {n N : ℕ} {γ : ℝ} (f : 0 < n) (g : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (b : (N : ℝ) ≤ γ * n) :
    (2 : ℝ) ^ 44 ≤ (16 * n : ℕ) / (N : ℝ) := by
  have d : (0 : ℝ) < n := by exact_mod_cast f
  have c : (0 : ℝ) < N := by exact_mod_cast g
  have a : (N : ℝ) ≤ (n : ℝ) / 2 ^ 40 := by
    calc
      (N : ℝ) ≤ γ * n := b
      _ ≤ (1 / (2 : ℝ) ^ 40) * n :=
        iD hγ d.le
      _ = (n : ℝ) / 2 ^ 40 := by ring
  apply (le_div_iff₀ c).2
  push_cast
  norm_num at a ⊢
  nlinarith
lemma da
    {n N : ℕ} {γ : ℝ} (b : 0 < n) (c : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (a : (N : ℝ) ≤ γ * n) :
    0 ≤ log ((16 * n : ℕ) / (N : ℝ)) := by
  apply log_nonneg
  exact (by norm_num : (1 : ℝ) ≤ 2 ^ 44).trans
    (db b c hγ a)
lemma e6
    {n N : ℕ} {γ : ℝ} (h : 0 < n) (j : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (d : (N : ℝ) ≤ γ * n) :
    log ((16 * n : ℕ) / (N : ℝ)) /
        ((16 * n : ℕ) / (N : ℝ)) ≤
      (28 / 5 : ℝ) ^ 2 / 2 ^ 44 := by
  let q : ℝ := (16 * n : ℕ) / (N : ℝ)
  have g : (2 : ℝ) ^ 44 ≤ q := db h j hγ d
  have c : exp 1 ≤ (2 : ℝ) ^ 44 := by
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have a : log q / q ≤ log ((2 : ℝ) ^ 44) / (2 : ℝ) ^ 44 :=
    Real.log_div_self_antitoneOn c (c.trans g) g
  have f : log 2 ≤ (7 / 10 : ℝ) :=
    log_two_lt_d9.le.trans (by norm_num)
  have b : log ((2 : ℝ) ^ 44) ≤ 44 * (7 / 10 : ℝ) := by
    rw [Real.log_pow]
    nlinarith
  dsimp only [q] at a
  calc
    log ((16 * n : ℕ) / (N : ℝ)) /
          ((16 * n : ℕ) / (N : ℝ)) ≤
        log ((2 : ℝ) ^ 44) / (2 : ℝ) ^ 44 := a
    _ ≤ (28 / 5 : ℝ) ^ 2 / 2 ^ 44 := by
      apply iE (b.trans (by norm_num)) (by positivity)
lemma gm
    {n N : ℕ} {γ : ℝ} (m : 0 < n) (p : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (h : (N : ℝ) ≤ γ * n) :
    sqrt N * sqrt n / n ≤ (1 : ℝ) / 2 ^ 20 := by
  have g : (0 : ℝ) < n := by exact_mod_cast m
  have l : (0 : ℝ) ≤ N := by positivity
  have f : (N : ℝ) ≤ (n : ℝ) / 2 ^ 40 := by
    calc
      (N : ℝ) ≤ γ * n := h
      _ ≤ (1 / (2 : ℝ) ^ 40) * n :=
        iD hγ g.le
      _ = (n : ℝ) / 2 ^ 40 := by ring
  have a : (sqrt n) ^ 2 = (n : ℝ) := iJ g.le
  have b : (sqrt N) ^ 2 = (N : ℝ) := iJ l
  have d : 0 ≤ sqrt N * sqrt n / (n : ℝ) := by positivity
  have j :
      (sqrt N * sqrt n / (n : ℝ)) ^ 2 = (N : ℝ) / n := by
    rw [div_pow, mul_pow, b, a]
    field_simp
  have c : (0 : ℝ) ≤ 1 / 2 ^ 20 := by positivity
  have k : (N : ℝ) / n ≤ (1 : ℝ) / 2 ^ 40 := by
    apply (iN g).2
    calc
      (N : ℝ) ≤ (n : ℝ) / 2 ^ 40 := f
      _ = ((1 : ℝ) / 2 ^ 40) * n := by ring
  nlinarith [iO
    (sqrt N * sqrt n / (n : ℝ) + (1 : ℝ) / 2 ^ 20)]
lemma gn
    {n N : ℕ} {γ : ℝ} (u : 0 < n) (v : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (g : (N : ℝ) ≤ γ * n) :
    sqrt (log ((16 * n : ℕ) / (N : ℝ))) *
        (sqrt N * sqrt n / n) ≤
      (28 / 5 : ℝ) / 2 ^ 20 := by
  let q : ℝ := (16 * n : ℕ) / (N : ℝ)
  let a : ℝ := sqrt N * sqrt n / n
  have s : (0 : ℝ) < n := by exact_mod_cast u
  have r : (0 : ℝ) < N := by exact_mod_cast v
  have t : 0 < q := by
    dsimp [q]
    positivity
  have p : 0 ≤ log q := by
    dsimp only [q]
    exact da u v hγ g
  have k : 0 ≤ a := by dsimp [a]; positivity
  have j : a ^ 2 = 16 / q := by
    have c : (sqrt n) ^ 2 = (n : ℝ) := iJ s.le
    have d : (sqrt N) ^ 2 = (N : ℝ) := iJ r.le
    dsimp [a, q]
    rw [div_pow, mul_pow, d, c]
    push_cast
    field_simp
  have l := e6 u v hγ g
  change log q / q ≤ (28 / 5 : ℝ) ^ 2 / 2 ^ 44 at l
  have b : (sqrt (log q)) ^ 2 = log q :=
    iJ p
  have h : 0 ≤ sqrt (log q) * a := by positivity
  have f : (0 : ℝ) ≤ (28 / 5 : ℝ) / 2 ^ 20 := by positivity
  have m :
      (sqrt (log q) * a) ^ 2 = 16 * (log q / q) := by
    rw [mul_pow, b, j]
    field_simp
  nlinarith
lemma d2
    {n N : ℕ} {γ : ℝ} (d : 0 < n) (f : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (b : (N : ℝ) ≤ γ * n) :
    exp (-(dc n N) ^ 2 / 196) =
      (N : ℝ) / (16 * n) := by
  have c := da d f hγ b
  have h : (0 : ℝ) < n := by exact_mod_cast d
  have g : (0 : ℝ) < N := by exact_mod_cast f
  rw [dc, mul_pow, iJ c]
  have a : (0 : ℝ) < (16 * n : ℕ) / (N : ℝ) := by positivity
  rw [show -((14 : ℝ) ^ 2 * log ((16 * n : ℕ) / (N : ℝ))) / 196 =
      -log ((16 * n : ℕ) / (N : ℝ)) by ring]
  rw [Real.exp_neg, exp_log a]
  push_cast
  field_simp
lemma d8
    {n : ℕ} (f : 0 < n) (F : aH n) {γ : ℝ}
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (a : 0 < F.base.card)
    (b : (F.base.card : ℝ) ≤ γ * n) :
    aw F
      (fun _ ↦ dc n F.base.card) := by
  classical
  apply d9 f
  · intro j
    exact iK (by norm_num) (iI _)
  · simp_rw [d2 f a hγ b]
    simp
    field_simp
    norm_num
  · intro j
    have g := gm f a hγ b
    have c :=
      gn f a hγ b
    have k : π ≤ (22 / 7 : ℝ) :=
      Real.pi_lt_d4.le.trans (by norm_num)
    rw [dc]
    simp only [aM]
    have d :
        0 ≤ (14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
          (sqrt F.base.card * sqrt n / n) := by
      have h := da f a hγ b
      positivity
    calc
      (14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
          sqrt (Fintype.card ↥F.base) *
          (24 * 128 * π * sqrt n / n) =
        (24 * 128 * π) *
          ((14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
            (sqrt F.base.card * sqrt n / n)) := by
          simp only [card_coe]
          ring
      _ ≤ (24 * 128 * (22 / 7 : ℝ)) *
          ((14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
            (sqrt F.base.card * sqrt n / n)) := by
          gcongr
      _ ≤ (24 * 128 * (22 / 7 : ℝ)) *
          (14 * ((28 / 5 : ℝ) / 2 ^ 20) + 30 * ((1 : ℝ) / 2 ^ 20)) := by
          apply iC _ (by positivity)
          calc
            (14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
                (sqrt F.base.card * sqrt n / n) =
              14 * (sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) *
                (sqrt F.base.card * sqrt n / n)) +
              30 * (sqrt F.base.card * sqrt n / n) := by ring
            _ ≤ 14 * ((28 / 5 : ℝ) / 2 ^ 20) +
                30 * ((1 : ℝ) / 2 ^ 20) := by gcongr
      _ ≤ 1 := by norm_num
lemma cS
    {n : ℕ} (F : aH n) (b : F.base.card = 0) :
    ∃ α : ↥F.base → ℝ,
      a5.aL α ∧
        ∀ j < n, |dj F α j| ≤ 1 := by
  classical
  have a : F.base = ∅ := Finset.card_eq_zero.mp b
  have c : IsEmpty ↥F.base := Finset.isEmpty_coe_sort.mpr a
  let α : ↥F.base → ℝ := fun _ ↦ 1
  refine ⟨α, fun I ↦ Or.inl rfl, ?_⟩
  intro j d
  simp [dj, d]
end

end ai

end

section

namespace ac

open scoped Interval
open Real Set MeasureTheory intervalIntegral

lemma gS (n : ℕ) (t : ℝ) :
    2 * sin t * (∑ j ∈ range n,
      cos (((2 * j + 1 : ℕ) : ℝ) * t)) =
      sin ((2 * n : ℕ) * t) := by
  have a (j : ℕ) :
      2 * sin t * cos (((2 * j + 1 : ℕ) : ℝ) * t) =
        sin (((2 * (j + 1) : ℕ) : ℝ) * t) -
          sin (((2 * j : ℕ) : ℝ) * t) := by
    rw [Real.two_mul_sin_mul_cos]
    have c : t - ((2 * j + 1 : ℕ) : ℝ) * t =
        -(((2 * j : ℕ) : ℝ) * t) := by
      push_cast
      ring
    have b : t + ((2 * j + 1 : ℕ) : ℝ) * t =
        ((2 * (j + 1) : ℕ) : ℝ) * t := by
      push_cast
      ring
    rw [c, b, sin_neg]
    ring
  calc
    2 * sin t * (∑ j ∈ range n,
        cos (((2 * j + 1 : ℕ) : ℝ) * t)) =
        ∑ j ∈ range n,
          (2 * sin t * cos (((2 * j + 1 : ℕ) : ℝ) * t)) := by
            rw [mul_sum]
    _ = ∑ j ∈ range n,
        (sin (((2 * (j + 1) : ℕ) : ℝ) * t) -
          sin (((2 * j : ℕ) : ℝ) * t)) := by
            apply sum_congr rfl
            intro j d
            exact a j
    _ = sin (((2 * n : ℕ) : ℝ) * t) - sin 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul,
        sin_zero] using
        (sum_range_sub
          (fun j : ℕ => sin (((2 * j : ℕ) : ℝ) * t)) n)
    _ = sin ((2 * n : ℕ) * t) := by simp
lemma gR (n : ℕ) {t : ℝ} (a : sin t ≠ 0) :
    2 * (∑ j ∈ range n,
      cos (((2 * j + 1 : ℕ) : ℝ) * t)) =
      sin ((2 * n : ℕ) * t) / sin t := by
  have h := gS n t
  apply (eq_div_iff a).2
  rw [← h]
  ring
lemma gT (u v : ℝ) :
    2 * sin u * sin v = cos (u - v) - cos (u + v) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

lemma fg (n : ℕ) {θ θ₀ : ℝ}
    (f : sin (θ - θ₀) ≠ 0) (c : sin (θ + θ₀) ≠ 0) :
    4 * (∑ j ∈ range n,
      sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
        sin (((2 * j + 1 : ℕ) : ℝ) * θ)) =
      sin ((2 * n : ℕ) * (θ - θ₀)) / sin (θ - θ₀) -
        sin ((2 * n : ℕ) * (θ + θ₀)) / sin (θ + θ₀) := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, mul_sum]
  have a (j : ℕ) :
      2 * (sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
        sin (((2 * j + 1 : ℕ) : ℝ) * θ)) =
        cos (((2 * j + 1 : ℕ) : ℝ) * (θ - θ₀)) -
          cos (((2 * j + 1 : ℕ) : ℝ) * (θ + θ₀)) := by
    calc
      2 * (sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
          sin (((2 * j + 1 : ℕ) : ℝ) * θ)) =
          2 * sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
            sin (((2 * j + 1 : ℕ) : ℝ) * θ) := by ring
      _ = cos ((((2 * j + 1 : ℕ) : ℝ) * θ₀) -
            (((2 * j + 1 : ℕ) : ℝ) * θ)) -
          cos ((((2 * j + 1 : ℕ) : ℝ) * θ₀) +
            (((2 * j + 1 : ℕ) : ℝ) * θ)) :=
        gT _ _
      _ = cos (((2 * j + 1 : ℕ) : ℝ) * (θ - θ₀)) -
          cos (((2 * j + 1 : ℕ) : ℝ) * (θ + θ₀)) := by
            have d : (((2 * j + 1 : ℕ) : ℝ) * θ₀) -
                (((2 * j + 1 : ℕ) : ℝ) * θ) =
                -(((2 * j + 1 : ℕ) : ℝ) * (θ - θ₀)) := by ring
            have b : (((2 * j + 1 : ℕ) : ℝ) * θ₀) +
                (((2 * j + 1 : ℕ) : ℝ) * θ) =
                ((2 * j + 1 : ℕ) : ℝ) * (θ + θ₀) := by ring
            rw [d, cos_neg, b]
  rw [sum_congr rfl (fun j _ => a j), sum_sub_distrib,
    mul_sub, gR n f, gR n c]
lemma bX {x : ℝ} (g : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (t : ℝ) := 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have a (t : ℝ) :
      deriv f t = -t + t ^ 3 / 6 + sin t := by
    simp (disch := fun_prop) [f]
    ring
  have b : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t d
    rw [a]
    have c : 0 ≤ t := by
      rw [interior_Ici, mem_Ioi] at d
      exact d.le
    linarith [sin_ge_sub_cube c]
  have h := b (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 by exact g) g
  dsimp [f] at h
  norm_num at h
  exact h
lemma gc {x : ℝ} (g : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (t : ℝ) := t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have a (t : ℝ) :
      deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
    simp (disch := fun_prop) [f]
    ring
  have b : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t d
    rw [a]
    have c : 0 ≤ t := by
      rw [interior_Ici, mem_Ioi] at d
      exact d.le
    linarith [bX c]
  have h := b (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 by exact g) g
  dsimp [f] at h
  norm_num at h
  exact h
lemma gf {x : ℝ} (a : 0 ≤ x) :
    sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  obtain rfl | hxpos := a.eq_or_lt
  · norm_num
  rw [iX hxpos.ne']
  apply (iN hxpos).2
  nlinarith [gc hxpos.le]
def gi (b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..b, sinc x

lemma gk {b : ℝ} (g : 0 ≤ b) :
    gi b ≤ b - b ^ 3 / 18 + b ^ 5 / 600 := by
  have f : IntervalIntegrable sinc volume 0 b :=
    j6 0 b
  have c : IntervalIntegrable (fun x : ℝ => 1 - x ^ 2 / 6) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => 1 - x ^ 2 / 6)).intervalIntegrable 0 b
  have d : IntervalIntegrable (fun x : ℝ => x ^ 4 / 120) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => x ^ 4 / 120)).intervalIntegrable 0 b
  have h : IntervalIntegrable
      (fun x : ℝ => 1 - x ^ 2 / 6 + x ^ 4 / 120) volume 0 b := c.add d
  have a := integral_mono_on g f h
    (fun x hx => gf hx.1)
  calc
    gi b = ∫ x in (0 : ℝ)..b, sinc x := rfl
    _ ≤ ∫ x in (0 : ℝ)..b, (1 - x ^ 2 / 6 + x ^ 4 / 120) := a
    _ = b - b ^ 3 / 18 + b ^ 5 / 600 := by
      rw [intervalIntegral.integral_add c d]
      simp [intervalIntegral.integral_sub, intervalIntegral.integral_div, integral_pow]
      ring
lemma gj : gi π < 2 := by
  have d := gk pi_pos.le
  have c : π < (3.15 : ℝ) := pi_lt_d2
  have b : (3.14 : ℝ) ^ 3 < π ^ 3 :=
    pow_lt_pow_left₀ pi_gt_d2 (by norm_num) (by norm_num)
  have a : π ^ 5 < (3.15 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
  norm_num at c b a ⊢
  nlinarith
end ac

end

open ac


section

namespace ah

open scoped Interval
open Set MeasureTheory

section

def f6 (n : ℕ) (x θ : ℝ) : ℝ :=
  4 * ∑ j ∈ range n,
    sin ((f4 j : ℝ) * x) *
      sin ((f4 j : ℝ) * θ)

def dR (n : ℕ) (I : aQ)
    (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2, f6 n x θ

lemma dT (n : ℕ)
    (I : aQ) (θ : ℝ) :
    dR n I θ =
      4 * ∑ j ∈ range n,
        (∫ x in I.1..I.2,
          sin ((f4 j : ℝ) * x)) *
            sin ((f4 j : ℝ) * θ) := by
  classical
  simp only [dR, f6,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const]
  · intro j a
    exact (by fun_prop : Continuous (fun x : ℝ ↦
      sin ((f4 j : ℝ) * x) *
        sin ((f4 j : ℝ) * θ))).intervalIntegrable _ _
lemma gG {n : ℕ}
    (F : aH n)
    (α : ↥F.base → ℝ) (θ : ℝ) :
    gD F α θ =
      (K * sqrt n) *
        ∑ I : ↥F.base, α I * dR n I.1 θ := by
  classical
  rw [show gD F α θ =
      ∑ j ∈ range n,
        (∑ I : ↥F.base,
          α I * (4 * K * sqrt n *
            ∫ x in I.1.1..I.1.2,
              sin ((f4 j : ℝ) * x))) *
          sin ((f4 j : ℝ) * θ) by
    simp only [gD,
      fb]
    apply sum_congr rfl
    intro j a
    rw [dj,
      dif_pos (Finset.mem_range.mp a)]
  ]
  simp_rw [dT]
  simp only [sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro j a
  ring
lemma gE {n : ℕ} (a : 0 < n)
    (F : aH n)
    (α : ↥F.base → ℝ) (θ : ℝ) :
    gD F α θ /
        (K * sqrt n) =
      ∑ I : ↥F.base, α I * dR n I.1 θ := by
  rw [gG]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num [K])
    (Real.sqrt_ne_zero'.2 (by exact_mod_cast a)))
lemma f7 (n : ℕ) {x θ : ℝ}
    (b : sin (x - θ) ≠ 0)
    (a : sin (x + θ) ≠ 0) :
    f6 n x θ =
      sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
        sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ) := by
  simpa [f6, f4, mul_comm] using
    (fg n
      (θ := x) (θ₀ := θ) b a)
lemma f8 (n : ℕ) {x θ : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < π / 2)
    (hθ : θ ∈ Icc 0 (π / 2))
    (c : x ≠ θ) :
    f6 n x θ =
      sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
        sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ) := by
  rcases hθ with ⟨ht₀, ht₁⟩
  apply f7
  · intro a
    have b : x - θ = 0 :=
      (sin_eq_zero_iff_of_lt_of_lt (by linarith [j1])
        (by linarith [j1])).mp a
    exact c (sub_eq_zero.mp b)
  · intro a
    have d : x + θ = 0 :=
      (sin_eq_zero_iff_of_lt_of_lt (by linarith [j1])
        (by linarith [j1])).mp a
    linarith
lemma dQ (n : ℕ)
    {a b θ : ℝ} (c : a ≤ b) (d : 0 < a) (f : b < π / 2)
    (hθ : θ ∈ Icc 0 (π / 2)) :
    (∫ x in a..b, f6 n x θ) =
      ∫ x in a..b,
        (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
          sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)) := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume θ] with x hxt hx
  rw [uIoc_of_le c] at hx
  exact f8 n
    (d.trans hx.1) (hx.2.trans_lt f) hθ hxt
lemma dS {n : ℕ}
    (c : 0 < n) (F : aH n)
    (I : aQ) (b : I ∈ F.base)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    dR n I θ =
      ∫ x in I.1..I.2,
        (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
          sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)) := by
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast c
  have a : 0 < 100 * π / (n : ℝ) := by positivity
  apply dQ n
  · exact F.ib I b
  · linarith [F.h7 I b |>.1]
  · linarith [F.h7 I b |>.2]
  · exact hθ
lemma gF {n : ℕ}
    (a : 0 < n) (F : aH n)
    (α : ↥F.base → ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    gD F α θ /
        (K * sqrt n) =
      ∑ I : ↥F.base, α I *
        ∫ x in I.1.1..I.1.2,
          (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
            sin ((2 * n : ℕ) * (x + θ)) /
              sin (x + θ)) := by
  rw [gE a]
  apply sum_congr rfl
  intro I hI
  rw [dS
    a F I.1 I.2 hθ]
end

end ah

end

section

namespace ag

open Set

section

open ai

def dU (θ : ℝ) (I : aQ) : ℝ :=
  max (I.1 - θ) (max (θ - I.2) 0)

lemma dX {θ : ℝ} {I : aQ}
    (hθ : aG I θ) :
    dU θ I = 0 := by
  rw [aG, mem_Icc] at hθ
  simp only [dU]
  rw [max_eq_right (sub_nonpos.mpr hθ.2)]
  rw [max_eq_right (sub_nonpos.mpr hθ.1)]

lemma dV {θ : ℝ} {I : aQ}
    (a : I.1 ≤ I.2) (hθ : θ ≤ I.1) :
    dU θ I = I.1 - θ := by
  have hθ' : θ ≤ I.2 := hθ.trans a
  simp only [dU]
  rw [max_eq_right (sub_nonpos.mpr hθ')]
  rw [max_eq_left (sub_nonneg.mpr hθ)]
lemma dW {θ : ℝ} {I : aQ}
    (a : I.1 ≤ I.2) (hθ : I.2 ≤ θ) :
    dU θ I = θ - I.2 := by
  have hθ' : I.1 ≤ θ := a.trans hθ
  simp only [dU]
  rw [max_eq_left (sub_nonneg.mpr hθ)]
  rw [max_eq_right]
  exact (sub_nonpos.mpr hθ').trans (sub_nonneg.mpr hθ)
def aN (n : ℕ) (θ : ℝ) (I : aQ) : Prop :=
  dU θ I < π / n

def ew {n : ℕ} (F : aH n) (θ : ℝ) :
    Finset aQ :=
  @Finset.filter _ (aN n θ) (decPred _) F.base

def aD {n : ℕ} (F : aH n) (θ : ℝ) : Prop :=
  ∃ I ∈ F.base, aG I θ

def ez {n : ℕ} (F : aH n) (θ : ℝ) :
    Finset aQ :=
  @Finset.filter _ (fun I ↦ aN n θ I ∧ I.2 < θ)
    (decPred _) F.base

def eA {n : ℕ} (F : aH n) (θ : ℝ) :
    Finset aQ :=
  @Finset.filter _ (fun I ↦ aN n θ I ∧ θ < I.1)
    (decPred _) F.base

def eu {n : ℕ} (F : aH n)
    (θ : ℝ) : Finset ↥F.base :=
  @Finset.filter ↥F.base (fun I ↦ aN n θ I.1)
    (decPred _) univ

lemma ex {n : ℕ}
    (F : aH n) (θ : ℝ) :
    ew F θ =
      (eu F θ).image (fun I ↦ I.1) := by
  classical
  ext I
  simp [ew, eu, and_comm]

lemma ci {n : ℕ} (f : 0 < n)
    (F : aH n) {θ : ℝ} {I J : aQ}
    (g : I ∈ F.base) (d : J ∈ F.base)
    (hθI : aG I θ) (hθJ : aG J θ) :
    I = J := by
  by_contra hne
  have a := F.ij g d hne θ hθI θ hθJ
  have b : (0 : ℝ) < n := by exact_mod_cast f
  have c : 0 < π / (n : ℝ) := iM j1 b
  exact (not_le_of_gt c) (by simpa using a)
lemma dY {n : ℕ} (j : 0 < n)
    (F : aH n) {θ : ℝ} {I J : aQ}
    (h : I ∈ F.base) (g : J ∈ F.base) (f : I ≠ J)
    (hθ : aG I θ) :
    π / n ≤ dU θ J := by
  have d : ¬aG J θ := by
    intro hθJ
    exact f (ci j F h g hθ hθJ)
  rw [aG, mem_Icc] at d
  rcases not_and_or.mp d with b | a
  · have b' : θ < J.1 := iV b
    rw [dV (F.ib J g) b'.le]
    have c := F.ij h g f θ hθ J.1
      ⟨le_rfl, F.ib J g⟩
    rw [abs_of_neg (sub_neg.mpr b')] at c
    linarith
  · have a' : J.2 < θ := iV a
    rw [dW (F.ib J g) a'.le]
    have c := F.ij h g f θ hθ J.2
      ⟨F.ib J g, le_rfl⟩
    rw [abs_of_pos (sub_pos.mpr a')] at c
    exact c
lemma ev {n : ℕ} (d : 0 < n)
    (F : aH n) {θ : ℝ} {I : aQ}
    (f : I ∈ F.base) (hθ : aG I θ) :
    eu F θ = {⟨I, f⟩} := by
  classical
  ext J
  simp only [eu, mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro a
    apply Subtype.ext
    by_contra hne
    have b := dY d F f J.property
      (fun h ↦ hne h.symm) hθ
    exact (not_lt_of_ge b) a
  · intro g
    subst J
    rw [aN, dX hθ]
    have c : (0 : ℝ) < n := by exact_mod_cast d
    exact iM j1 c
lemma bt {n : ℕ}
    (F : aH n) (θ : ℝ) :
    (eu F θ).card = (ew F θ).card := by
  rw [ex]
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm

lemma ey {n : ℕ}
    (F : aH n) {θ : ℝ}
    (b : ¬aD F θ) :
    ew F θ =
      ez F θ ∪ eA F θ := by
  classical
  ext I
  simp only [ew, ez, eA,
    mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hI, hnear⟩
    have a : ¬aG I θ := fun h ↦ b ⟨I, hI, h⟩
    rw [aG, mem_Icc] at a
    rcases not_and_or.mp a with hright | hleft
    · exact Or.inr ⟨hI, hnear, iV hright⟩
    · exact Or.inl ⟨hI, hnear, iV hleft⟩
  · rintro (hleft | hright)
    · exact ⟨hleft.1, hleft.2.1⟩
    · exact ⟨hright.1, hright.2.1⟩
lemma bw {n : ℕ} (_hn : 0 < n)
    (F : aH n) (θ : ℝ) :
    (ez F θ).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro I hI J hJ
  simp only [ez, mem_filter] at hI hJ
  by_contra hne
  have a := F.ij hI.1 hJ.1 hne I.2
    ⟨F.ib I hI.1, le_rfl⟩ J.2 ⟨F.ib J hJ.1, le_rfl⟩
  have d : θ - I.2 < π / n := by
    rw [← dW (F.ib I hI.1) hI.2.2.le]
    exact hI.2.1
  have c : θ - J.2 < π / n := by
    rw [← dW (F.ib J hJ.1) hJ.2.2.le]
    exact hJ.2.1
  have b : |I.2 - J.2| < π / n := by
    rw [abs_lt]
    constructor <;> linarith [hI.2.2, hJ.2.2]
  exact (not_lt_of_ge a) b
lemma bx {n : ℕ} (_hn : 0 < n)
    (F : aH n) (θ : ℝ) :
    (eA F θ).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro I hI J hJ
  simp only [eA, mem_filter] at hI hJ
  by_contra hne
  have a := F.ij hI.1 hJ.1 hne I.1
    ⟨le_rfl, F.ib I hI.1⟩ J.1 ⟨le_rfl, F.ib J hJ.1⟩
  have d : I.1 - θ < π / n := by
    rw [← dV (F.ib I hI.1) hI.2.2.le]
    exact hI.2.1
  have c : J.1 - θ < π / n := by
    rw [← dV (F.ib J hJ.1) hJ.2.2.le]
    exact hJ.2.1
  have b : |I.1 - J.1| < π / n := by
    rw [abs_lt]
    constructor <;> linarith [hI.2.2, hJ.2.2]
  exact (not_lt_of_ge a) b
lemma bv {n : ℕ} (b : 0 < n)
    (F : aH n) {θ : ℝ}
    (a : ¬aD F θ) :
    (ew F θ).card ≤ 2 := by
  rw [ey F a]
  calc
    (ez F θ ∪ eA F θ).card ≤
        (ez F θ).card +
          (eA F θ).card :=
      card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add
      (bw b F θ)
      (bx b F θ)
    _ = 2 := rfl
lemma bu {n : ℕ}
    (b : 0 < n) (F : aH n) {θ : ℝ}
    (a : ¬aD F θ) :
    (eu F θ).card ≤ 2 := by
  rw [bt]
  exact bv b F a
lemma cN {n : ℕ}
    (f : 0 < n) (F : aH n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    (c : aI F θ) :
    ∃! I : aQ, I ∈ F.base ∧ aG I θ := by
  rcases c with ⟨I, hI, a | hneg | hreflect | htranslate⟩
  · refine ⟨I, ⟨hI, a⟩, ?_⟩
    rintro J ⟨hJ, hθJ⟩
    exact ci f F hJ hI hθJ a
  · have b := F.io I hI
    rw [aG, mem_Icc] at hneg
    have hθ0 : θ = 0 := by linarith [hθ.1, b.1, hneg.1]
    have a : aG I θ := by
      rw [aG, mem_Icc]
      simpa [hθ0] using hneg
    refine ⟨I, ⟨hI, a⟩, ?_⟩
    rintro J ⟨hJ, hθJ⟩
    exact ci f F hJ hI hθJ a
  · have b := F.io I hI
    rw [aG, mem_Icc] at hreflect
    have hθMid : θ = π / 2 := by
      linarith [hθ.2, b.2, hreflect.2]
    have d : π - θ = θ := by
      rw [hθMid]
      ring
    have a : aG I θ := by
      rw [aG, mem_Icc, ← d]
      exact hreflect
    refine ⟨I, ⟨hI, a⟩, ?_⟩
    rintro J ⟨hJ, hθJ⟩
    exact ci f F hJ hI hθJ a
  · have b := F.io I hI
    rw [aG, mem_Icc] at htranslate
    exfalso
    nlinarith [hθ.2, b.1, htranslate.1, j1]
lemma cO {n : ℕ}
    (d : 0 < n) (F : aH n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    (a : aI F θ) :
    ∃! I : ↥F.base, aG I.1 θ := by
  obtain ⟨I, c, b⟩ :=
    cN d F hθ a
  refine ⟨⟨I, c.1⟩, c.2, ?_⟩
  intro J hθJ
  apply Subtype.ext
  exact b J.1 ⟨J.property, hθJ⟩
lemma gy {n : ℕ} (b : 0 < n)
    (F : aH n) {θ : ℝ} {I : aQ}
    (a : I ∈ F.base) (hθ : aG I θ)
    (f : ↥F.base → ℝ) :
    ∑ J ∈ eu F θ, f J = f ⟨I, a⟩ := by
  rw [ev b F a hθ]
  simp
lemma b3 {n : ℕ}
    (d : 0 < n) (F : aH n) {θ C : ℝ}
    (b : ¬aD F θ) (g : 0 ≤ C)
    (f : ↥F.base → ℝ)
    (c : ∀ I ∈ eu F θ, |f I| ≤ C) :
    |∑ I ∈ eu F θ, f I| ≤ 2 * C := by
  classical
  have a := bu d F b
  calc
    |∑ I ∈ eu F θ, f I| ≤
        ∑ I ∈ eu F θ, |f I| := by
          exact iY _ _
    _ ≤ ∑ _I ∈ eu F θ, C := by
      exact sum_le_sum fun I hI ↦ c I hI
    _ = ((eu F θ).card : ℝ) * C := by simp
    _ ≤ 2 * C := by
      gcongr
      exact_mod_cast a
end

end ag

end

open ag


section
namespace al
open scoped Interval
open Real Set MeasureTheory intervalIntegral

lemma gl {x : ℝ} (c : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have g : ∀ t ≥ 0, 0 ≤ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t b ↦
    (by norm_num : (0 : ℝ) ≤ cos 0 - (1 - 0 ^ 2 / 2 + 0 ^ 4 / 24 - 0 ^ 6 / 720)).trans
      (monotoneOn_of_deriv_nonneg (convex_Ici 0) (f := fun u ↦ cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (by fun_prop) (by fun_prop) (fun u a ↦ by
        rw [interior_Ici, mem_Ioi] at a
        rw [show deriv (fun u ↦ cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) u =
          -sin u + u - u ^ 3 / 6 + u ^ 5 / 120 by simp (disch := fun_prop); ring]
        linarith [gc a.le]) (by simp) b b)
  have d := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (f := fun u ↦ sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (by fun_prop) (by fun_prop)
    (fun u a ↦ by
      rw [interior_Ici, mem_Ioi] at a
      rw [show deriv (fun u ↦ sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) u =
        cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) by simp (disch := fun_prop); ring]
      exact g u a.le) (by simp) c c
  norm_num at d; linarith
lemma g5 (x : ℝ) : gi (-x) = -gi x := by
  rw [gi, gi, ← neg_zero (G := ℝ), ← integral_comp_neg]
  simp only [sinc_neg, neg_zero]; exact integral_symm 0 x

lemma g7 (n : ℕ) (g : 0 < n) (L U θ : ℝ) :
    ∫ x in L..U, 2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ)) =
      gi (2 * (n : ℝ) * (U - θ)) - gi (2 * (n : ℝ) * (L - θ)) := by
  have c : (2 * (n : ℝ)) ≠ 0 := by positivity
  have d := intervalIntegral.integral_comp_mul_add (f := sinc) c (-(2 * (n : ℝ) * θ)) (a := L) (b := U)
  rw [intervalIntegral.integral_const_mul, show (fun x ↦ sinc (2 * (n : ℝ) * (x - θ))) =
      fun x ↦ sinc (2 * (n : ℝ) * x + -(2 * (n : ℝ) * θ)) by ext x; congr 1; ring, d,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ c, one_mul,
      show 2 * (n : ℝ) * L + -(2 * (n : ℝ) * θ) = 2 * (n : ℝ) * (L - θ) by ring,
      show 2 * (n : ℝ) * U + -(2 * (n : ℝ) * θ) = 2 * (n : ℝ) * (U - θ) by ring]
  have hi (a b : ℝ) : IntervalIntegrable sinc volume a b := j6 a b
  dsimp [gi]
  linarith [j3 (hi 0 (2 * (n : ℝ) * (L - θ)))
    (hi (2 * (n : ℝ) * (L - θ)) (2 * (n : ℝ) * (U - θ)))]
lemma gg (c : ℝ) : Continuous fun x ↦ sinc (x + c) :=
  continuous_sinc.comp (continuous_id.add continuous_const)

lemma dL {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (c : ∀ t ∈ Icc a b, f t ≤ 0) :
    ∫ t in a..b, f t ≤ 0 := by
  linarith [integral_nonneg (μ := volume) h (f := fun t ↦ -f t) fun t d ↦ neg_nonneg.mpr (c t d),
    intervalIntegral.integral_neg (μ := volume) (a := a) (b := b) (f := f)]
lemma g0 : (4 : ℝ) / 3 ≤ gi (2 * π) := by
  have z : gi (2 * π) = ∫ x in (0 : ℝ)..π, (sinc x + sinc (x + π)) := by
    have t : (∫ x in π..(2 * π), sinc x) = ∫ x in (0 : ℝ)..π, sinc (x + π) := by
      have := (integral_comp_add_right (f := sinc) π (a := 0) (b := π)).symm
      simp only [zero_add, ← two_mul] at this; exact this
    rw [gi, ← j3 (j6 0 π)
      (j6 π (2 * π)), t,
      ← intervalIntegral.integral_add (j6 0 π) ((gg π).intervalIntegrable 0 π)]
  rw [z]
  let p (x : ℝ) := 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040
  let q (x : ℝ) := 1 - x / π + (x / π) ^ 2 - (x / π) ^ 3
  have s : ∀ x ∈ Icc (0 : ℝ) π, p x * q x ≤ sinc x + sinc (x + π) := fun x g ↦ by
    have u : 0 ≤ q x := by
      have : x / π ≤ 1 := (div_le_one j1).2 g.2
      have : 0 ≤ x / π := iL g.1 pi_pos.le
      dsimp [q]; nlinarith [iO (x / π)]
    have n : q x ≤ π / (x + π) := by
      rw [le_div_iff₀ (by linarith [j1, g.1])]; dsimp [q]; field_simp [j0]; ring_nf; nlinarith [iO (x ^ 2)]
    have v : p x ≤ sinc x := by
      rcases g.1.eq_or_lt with rfl | c
      · norm_num [p]
      · rw [iX c.ne', le_div_iff₀ c]; dsimp [p]; nlinarith [gl c.le]
    have r : 0 ≤ sinc x := by
      rcases g.1.eq_or_lt with rfl | c
      · simp
      · rw [iX c.ne']; exact iL (sin_nonneg_of_nonneg_of_le_pi g.1 g.2) g.1
    have m : sinc x + sinc (x + π) = sinc x * (π / (x + π)) := by
      by_cases hx0 : x = 0
      · subst hx0; simp [iX j0]
      · have c : x + π ≠ 0 := by linarith [j1, g.1]
        rw [iX hx0, iX c, sin_add_pi]; field_simp [hx0, c]; ring
    rw [m]; exact (iD v u).trans (iC n r)
  let F (x : ℝ) := -x ^ 7 / 35280 + x ^ 5 / 600 - x ^ 3 / 18 + x +
    x ^ 8 / (40320 * π) - x ^ 6 / (720 * π) + x ^ 4 / (24 * π) - x ^ 2 / (2 * π) -
    x ^ 9 / (45360 * π ^ 2) + x ^ 7 / (840 * π ^ 2) - x ^ 5 / (30 * π ^ 2) + x ^ 3 / (3 * π ^ 2) +
    x ^ 10 / (50400 * π ^ 3) - x ^ 8 / (960 * π ^ 3) + x ^ 6 / (36 * π ^ 3) - x ^ 4 / (4 * π ^ 3)
  have l : ∫ x in (0 : ℝ)..π, p x * q x = -(73 * π ^ 7) / 12700800 + 43 * π ^ 5 / 100800 - 7 * π ^ 3 / 360 + 7 * π / 12 := by
    have y : ∀ x ∈ uIcc (0 : ℝ) π, HasDerivAt F (p x * q x) x := fun x _ ↦
      ((by fun_prop : DifferentiableAt ℝ F x).hasDerivAt).congr_deriv (by dsimp [F, p, q]; simp (disch := fun_prop); field_simp [j0]; ring)
    rw [integral_eq_sub_of_hasDerivAt y ((by fun_prop : Continuous fun x ↦ p x * q x).intervalIntegrable 0 π)]
    dsimp [F]; field_simp [j0]; ring
  have d := integral_mono_on (μ := volume) pi_pos.le ((by fun_prop : Continuous fun x ↦ p x * q x).intervalIntegrable 0 π)
    ((continuous_sinc.add (gg π)).intervalIntegrable 0 π) s
  rw [l] at d
  change _ ≤ ∫ x in (0 : ℝ)..π, (sinc x + sinc (x + π)) at d
  have w : (3.14 : ℝ) < π := pi_gt_d2
  have h : π ^ 3 < (3.15 : ℝ) ^ 3 := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
  have k : (3.14 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ pi_gt_d2 (by norm_num) (by norm_num)
  have j : π ^ 7 < (3.15 : ℝ) ^ 7 := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
  norm_num at h k j; linarith
lemma gh (k : ℕ) {t : ℝ} (b : t ∈ Icc ((k : ℝ) * π) ((k + 1 : ℕ) * π)) :
    (Even k → 0 ≤ sinc t) ∧ (Odd k → sinc t ≤ 0) := by
  have d : 0 ≤ t := (iK (Nat.cast_nonneg k) pi_pos.le).trans b.1
  have g : t - k * π ∈ Icc 0 π := ⟨by linarith [b.1], by push_cast at b; linarith [b.2]⟩
  have a : sin t = (-1 : ℝ) ^ k * sin (t - k * π) := by
    have := sin_add_nat_mul_pi (t - k * π) k; rw [sub_add_cancel] at this; rw [this]
  have c : 0 ≤ sin (t - k * π) := sin_nonneg_of_nonneg_of_le_pi g.1 g.2
  constructor <;> intro f
  · rcases d.eq_or_lt with rfl | htp
    · simp
    · rw [iX htp.ne', a, f.neg_one_pow, one_mul]; exact iL c htp.le
  · rcases d.eq_or_lt with rfl | htp
    · exfalso; obtain ⟨m, rfl⟩ := f; have : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) * π := by positivity
      linarith [b.1]
    · rw [iX htp.ne', a, f.neg_one_pow, neg_one_mul, neg_div]; exact neg_nonpos.mpr (iL c htp.le)
lemma g8 (k : ℕ) :
    gi ((k + 2 : ℕ) * π) - gi ((k : ℝ) * π) =
      ∫ u in (0 : ℝ)..π, (sinc (u + k * π) + sinc (u + (k + 1 : ℕ) * π)) := by
  have hi (a b : ℝ) : IntervalIntegrable sinc volume a b := j6 a b
  have g := j3 (hi 0 (k * π)) (hi (k * π) ((k + 2 : ℕ) * π))
  have h := j3 (hi (k * π) ((k + 1 : ℕ) * π)) (hi ((k + 1 : ℕ) * π) ((k + 2 : ℕ) * π))
  have c (m : ℕ) : ∫ x in ((m : ℝ) * π)..((m + 1 : ℕ) * π), sinc x = ∫ u in (0 : ℝ)..π, sinc (u + m * π) := by
    have := (integral_comp_add_right (f := sinc) ((m : ℝ) * π) (a := 0) (b := π)).symm
    have j : (0 : ℝ) + (m : ℝ) * π = (m : ℝ) * π := zero_add _
    have d : π + (m : ℝ) * π = ((m + 1 : ℕ) : ℝ) * π := by push_cast; ring
    rw [j, d] at this; exact this
  dsimp [gi]; rw [← g, add_sub_cancel_left, ← h, c k, c (k + 1),
    intervalIntegral.integral_add ((gg _).intervalIntegrable 0 π) ((gg _).intervalIntegrable 0 π)]
lemma g6 (k : ℕ) :
    (Even k → 0 ≤ gi ((k + 2 : ℕ) * π) - gi ((k : ℝ) * π)) ∧
    (Odd k → gi ((k + 2 : ℕ) * π) - gi ((k : ℝ) * π) ≤ 0) := by
  have c : ∀ u ∈ Icc (0 : ℝ) π,
      (Even k → 0 ≤ sinc (u + k * π) + sinc (u + (k + 1 : ℕ) * π)) ∧
      (Odd k → sinc (u + k * π) + sinc (u + (k + 1 : ℕ) * π) ≤ 0) := fun u a ↦ by
    have j : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi a.1 a.2
    have h : 0 < u + (k + 1 : ℕ) * π := by push_cast; nlinarith [j1, a.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    by_cases j' : u + k * π = 0
    · have l : u = 0 := by nlinarith [j1, a.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have m : k = 0 := by
        by_contra hkn; have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hkn
        nlinarith [j1, a.1]
      subst l m; simp [iX j0]
    · have d : 0 < u + k * π := lt_of_le_of_ne (by nlinarith [j1, a.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (Ne.symm j')
      have n : (u + (k + 1 : ℕ) * π)⁻¹ ≤ (u + k * π)⁻¹ := inv_anti₀ d (by push_cast; linarith [j1])
      have g : sinc (u + k * π) + sinc (u + (k + 1 : ℕ) * π) =
          (-1 : ℝ) ^ k * (sin u * ((u + k * π)⁻¹ - (u + (k + 1 : ℕ) * π)⁻¹)) := by
        rw [iX d.ne', iX h.ne', sin_add_nat_mul_pi, sin_add_nat_mul_pi,
          pow_succ]; field_simp [d.ne', h.ne']; ring
      rw [g]
      have b : 0 ≤ sin u * ((u + k * π)⁻¹ - (u + (k + 1 : ℕ) * π)⁻¹) := iK j (sub_nonneg.mpr n)
      exact ⟨fun f ↦ by rw [f.neg_one_pow, one_mul]; exact b,
        fun f ↦ by rw [f.neg_one_pow, neg_one_mul]; exact neg_nonpos.mpr b⟩
  rw [g8 k]; constructor <;> intro f
  · exact integral_nonneg pi_pos.le fun u a ↦ (c u a).1 f
  · exact dL pi_pos.le fun u a ↦ (c u a).2 f
lemma g4 {x : ℝ} (z : 0 ≤ x) :
    0 ≤ gi x ∧ gi x ≤ 2 ∧ (2 * π ≤ x → (4 : ℝ) / 3 ≤ gi x) := by
  have j : ∀ m : ℕ, 0 ≤ gi ((2 * m : ℕ) * π) ∧ (1 ≤ m → (4 : ℝ) / 3 ≤ gi ((2 * m : ℕ) * π)) := by
    intro m; induction m with
    | zero => simp [gi]
    | succ m ih =>
      have y := (g6 (2 * m)).1 (even_two_mul m)
      have n : ((2 * (m + 1) : ℕ) : ℝ) * π = ((2 * m + 2 : ℕ) : ℝ) * π := by push_cast; ring
      rw [n]; refine ⟨by linarith [ih.1], fun hm ↦ ?_⟩
      rcases m with _ | m
      · simpa using g0
      · linarith [ih.2 (by omega)]
  have l : ∀ m : ℕ, gi ((2 * m + 1 : ℕ) * π) ≤ gi π := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have y := (g6 (2 * m + 1)).2 (odd_two_mul_add_one m)
      have n : ((2 * (m + 1) + 1 : ℕ) : ℝ) * π = ((2 * m + 1 + 2 : ℕ) : ℝ) * π := by push_cast; ring
      rw [n]; linarith
  let k := ⌊x / π⌋₊
  have d : (k : ℝ) * π ≤ x := (le_div_iff₀ j1).mp (Nat.floor_le (iL z pi_pos.le))
  have c : x ≤ (k + 1 : ℕ) * π := by
    have := (Nat.lt_floor_add_one (x / π)).le; rw [iN j1] at this; push_cast; linarith
  have hi (a b : ℝ) : IntervalIntegrable sinc volume a b := j6 a b
  have g : gi x - gi ((k : ℝ) * π) = ∫ t in ((k : ℝ) * π)..x, sinc t := by
    dsimp [gi]; linarith [j3 (hi 0 (k * π)) (hi (k * π) x)]
  have h : gi ((k + 1 : ℕ) * π) - gi x = ∫ t in x..((k + 1 : ℕ) * π), sinc t := by
    dsimp [gi]; linarith [j3 (hi 0 x) (hi x ((k + 1 : ℕ) * π))]
  rcases Nat.even_or_odd k with ⟨m, hk⟩ | ⟨m, hk⟩
  · have v : k = 2 * m := by omega
    rw [v] at g h d c
    have r : 0 ≤ gi x - gi (((2 * m : ℕ) : ℝ) * π) := by
      rw [g]; exact integral_nonneg d fun t f ↦ (gh (2 * m) ⟨f.1, f.2.trans c⟩).1 (even_two_mul m)
    have s : 0 ≤ gi ((2 * m + 1 : ℕ) * π) - gi x := by
      rw [h]; exact integral_nonneg c fun t f ↦ (gh (2 * m) ⟨d.trans f.1, f.2⟩).1 (even_two_mul m)
    refine ⟨by linarith [(j m).1], by linarith [l m, gj], fun h2 ↦ ?_⟩
    have u : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      subst this; push_cast at c; linarith [j1]
    linarith [(j m).2 u]
  · rw [hk] at g h d c
    have q : gi x - gi (((2 * m + 1 : ℕ) : ℝ) * π) ≤ 0 := by
      rw [g]; exact dL d fun t f ↦ (gh (2 * m + 1) ⟨f.1, f.2.trans c⟩).2 ⟨m, rfl⟩
    have p : gi ((2 * m + 2 : ℕ) * π) - gi x ≤ 0 := by
      rw [show (2 * m + 2 : ℕ) = (2 * m + 1) + 1 by omega, h]
      exact dL c fun t f ↦ (gh (2 * m + 1) ⟨d.trans f.1, f.2⟩).2 ⟨m, rfl⟩
    have w : ((2 * m + 2 : ℕ) : ℝ) * π = ((2 * (m + 1) : ℕ) : ℝ) * π := by push_cast; ring
    rw [w] at p
    exact ⟨by linarith [(j (m + 1)).1], by linarith [l m, gj],
      fun _ ↦ by linarith [(j (m + 1)).2 (by omega)]⟩
lemma g3 {u v : ℝ} (j : 0 ≤ u) (k : 0 ≤ v) (g : u + v = 2 * π) :
    (4 : ℝ) / 3 ≤ gi u + gi v := by
  suffices h : ∀ w ∈ Icc (0 : ℝ) π, (4 : ℝ) / 3 ≤ gi w + gi (2 * π - w) by
    rcases le_total u π with hle | hle
    · rw [show v = 2 * π - u by linarith]; exact h u ⟨j, hle⟩
    · rw [show u = 2 * π - v by linarith, add_comm]; exact h v ⟨k, by linarith⟩
  intro w d
  have m : 0 ≤ gi w := integral_nonneg d.1 fun t c ↦
    (gh 0 (by simpa using ⟨c.1, c.2.trans d.2⟩)).1 ⟨0, rfl⟩
  have n : ∫ t in (2 * π - w)..(2 * π), sinc t ≤ 0 :=
    dL (by linarith [d.1]) fun t c ↦
      (gh 1 (by push_cast; exact ⟨by linarith [c.1, d.2], by linarith [c.2]⟩)).2 ⟨0, rfl⟩
  have hi (a b : ℝ) : IntervalIntegrable sinc volume a b := j6 a b
  have l := j3 (hi 0 (2 * π - w)) (hi (2 * π - w) (2 * π))
  have f := g0; dsimp [gi] at *; linarith
lemma ft (n : ℕ) (h : 0 < n) (a b : ℤ) (j : a < b)
    (_hshort : (b : ℝ) * π / n - (a : ℝ) * π / n ≤ 6 * π / n)
    {θ : ℝ} (hθ : θ ∈ Icc ((a : ℝ) * π / n) ((b : ℝ) * π / n)) :
    (∫ x in (a : ℝ) * π / n..(b : ℝ) * π / n, 2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))) ∈ Icc ((4 : ℝ) / 3) 4 := by
  let u := 2 * (n : ℝ) * (θ - (a : ℝ) * π / n)
  let v := 2 * (n : ℝ) * ((b : ℝ) * π / n - θ)
  have d : 0 ≤ u := iK (by positivity) (sub_nonneg.2 hθ.1)
  have c : 0 ≤ v := iK (by positivity) (sub_nonneg.2 hθ.2)
  have f : u + v = 2 * ((b - a : ℤ) : ℝ) * π := by
    have : (n : ℝ) ≠ 0 := by positivity
    dsimp [u, v]; push_cast; field_simp; ring
  have g : (4 : ℝ) / 3 ≤ gi u + gi v := by
    by_cases h1 : b - a = 1
    · exact g3 d c (by rw [f, h1]; norm_num)
    · have k : (2 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ b - a)
      rcases le_total (2 * π) u with hu2 | hu2
      · linarith [(g4 d).2.2 hu2, (g4 c).1]
      · linarith [(g4 c).2.2 (by nlinarith [j1]), (g4 d).1]
  rw [g7 n h, show 2 * (n : ℝ) * ((a : ℝ) * π / n - θ) = -u by dsimp [u]; ring, g5]
  exact ⟨by linarith, by linarith [(g4 d).2.1, (g4 c).2.1]⟩
lemma fu (n : ℕ) (h : 0 < n) (a b : ℤ) (f : a < b)
    (_hshort : (b : ℝ) * π / n - (a : ℝ) * π / n ≤ 6 * π / n) {θ : ℝ}
    (c : (θ ≤ (a : ℝ) * π / n ∧ (a : ℝ) * π / n - θ ≤ π / n) ∨
      ((b : ℝ) * π / n ≤ θ ∧ θ - (b : ℝ) * π / n ≤ π / n)) :
    |∫ x in (a : ℝ) * π / n..(b : ℝ) * π / n, 2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))| ≤ 2 := by
  have d : (a : ℝ) * π / n ≤ (b : ℝ) * π / n :=
    iE (iD (by exact_mod_cast f.le) pi_pos.le) (by positivity)
  rw [g7 n h]
  rcases c with ⟨hl, _⟩ | ⟨hr, _⟩
  · have g := g4 (iK (by positivity) (sub_nonneg.2 hl) : 0 ≤ 2 * (n : ℝ) * ((a : ℝ) * π / n - θ))
    have j := g4 (iK (by positivity) (sub_nonneg.2 (hl.trans d)) : 0 ≤ 2 * (n : ℝ) * ((b : ℝ) * π / n - θ))
    rw [abs_le]; constructor <;> linarith
  · have g := g4 (iK (by positivity) (sub_nonneg.2 hr) : 0 ≤ 2 * (n : ℝ) * (θ - (b : ℝ) * π / n))
    have j := g4 (iK (by positivity) (sub_nonneg.2 (d.trans hr)) : 0 ≤ 2 * (n : ℝ) * (θ - (a : ℝ) * π / n))
    rw [show 2 * (n : ℝ) * ((b : ℝ) * π / n - θ) = -(2 * (n : ℝ) * (θ - (b : ℝ) * π / n)) by ring,
      show 2 * (n : ℝ) * ((a : ℝ) * π / n - θ) = -(2 * (n : ℝ) * (θ - (a : ℝ) * π / n)) by ring,
      g5, g5, abs_le]
    constructor <;> linarith
end al

lemma cn (s : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (L U : ℝ)
    (g : ∀ I ∈ s, I.1 < I.2) (k : L ≤ U)
    (b : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (l : Set.Pairwise (↑s : Set (ℝ × ℝ)) (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (c : MonotoneOn f (Set.Icc L U)) :
    ∑ I ∈ s, (f I.2 - f I.1) ≤ f U - f L := by
  induction hn : s.card generalizing s U with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, sum_empty]
    linarith [c ⟨le_rfl, k⟩ ⟨k, le_rfl⟩ k]
  | succ m ih =>
    obtain ⟨M, q, r⟩ := Finset.exists_max_image s Prod.snd (Finset.card_pos.mp (by omega))
    let s' := s.erase M
    have p : s'.card = m := by rw [Finset.card_erase_of_mem q, hn]; omega
    have a := b M q
    have d := g M q
    have j : ∀ J ∈ s', J.2 ≤ M.1 := fun J hJ ↦ by
      have n := Finset.mem_of_mem_erase hJ
      have t : J ≠ M := Finset.ne_of_mem_erase hJ
      rcases l n q t with h | h
      · exact h
      · exfalso; have := r J n; linarith [g J n]
    have u := ih s' M.1 (fun J hJ ↦ g J (Finset.mem_of_mem_erase hJ)) a.1
      (fun J hJ ↦ ⟨(b J (Finset.mem_of_mem_erase hJ)).1, j J hJ⟩)
      (l.mono (by simp [s']))
      (c.mono (Set.Icc_subset_Icc_right (d.le.trans a.2))) p
    rw [← Finset.add_sum_erase s _ q]
    have v : f M.2 ≤ f U := c ⟨a.1.trans d.le, a.2⟩ ⟨k, le_rfl⟩ a.2
    linarith
lemma cl (s : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (L U : ℝ)
    (d : ∀ I ∈ s, I.1 < I.2) (g : L ≤ U)
    (a : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (c : Set.Pairwise (↑s : Set (ℝ × ℝ)) (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (b : AntitoneOn f (Set.Icc L U)) :
    ∑ I ∈ s, (f I.1 - f I.2) ≤ f L - f U := by
  simpa only [Pi.neg_apply, neg_sub_neg] using
    cn s (-f) L U d g a c (fun _ hx _ hy hxy ↦ neg_le_neg (b hx hy hxy))
lemma bp {n : ℕ} (a : 0 < n) (F : ai.aH n) :
    Set.Pairwise (↑F.base : Set (ℝ × ℝ)) (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1) := by
  intro I hI J hJ hne
  have b : 0 < π / (n : ℝ) := iM j1 (by exact_mod_cast a)
  rcases le_total I.1 J.1 with h | h
  · left; by_contra hc
    linarith [show π / (n : ℝ) ≤ 0 by simpa using F.ij hI hJ hne J.1 ⟨h, (iV hc).le⟩ J.1 ⟨le_rfl, F.ib J hJ⟩]
  · right; by_contra hc
    linarith [show π / (n : ℝ) ≤ 0 by simpa using F.ij hI hJ hne I.1 ⟨le_rfl, F.ib I hI⟩ I.1 ⟨h, (iV hc).le⟩]

end

section

namespace af

open Real Set

section

def b9 : ℝ → ℝ :=
  dslope (fun u : ℝ ↦ (sinc u)⁻¹) 0

@[simp] lemma bh : b9 0 = 0 := by
  rw [b9, dslope_same]
  have b : AnalyticAt ℝ sinc 0 := by
    rw [sinc_eq_dslope]
    exact analyticAt_sin.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt
  have f : DifferentiableAt ℝ (fun u : ℝ ↦ (sinc u)⁻¹) 0 :=
    (b.inv (by simp)).differentiableAt
  let d := deriv (fun u : ℝ ↦ (sinc u)⁻¹) 0
  have g : HasDerivAt (fun u : ℝ ↦ (sinc u)⁻¹) d 0 := f.hasDerivAt
  have a : HasDerivAt (fun u : ℝ ↦ (sinc (-u))⁻¹) (-d) 0 := by
    have c := HasDerivAt.comp_of_eq (x := (0 : ℝ)) g
      (hasDerivAt_neg 0) (by simp)
    simpa [d, Function.comp_def] using c
  have a' : HasDerivAt (fun u : ℝ ↦ (sinc u)⁻¹) (-d) 0 := by
    simpa only [sinc_neg] using a
  have := g.unique a'
  dsimp [d] at this ⊢
  linarith
lemma bc {u : ℝ} (c : u ≠ 0)
    (b : sin u ≠ 0) :
    b9 u = 1 / sin u - 1 / u := by
  have a : u * b9 u = (sinc u)⁻¹ - 1 := by
    simpa [b9] using
      (sub_smul_dslope (fun x : ℝ ↦ (sinc x)⁻¹) 0 u)
  apply (mul_left_cancel₀ c)
  rw [a, iX c]
  field_simp [c, b]
lemma bk : AnalyticAt ℝ sinc 0 := by
  rw [sinc_eq_dslope]
  exact analyticAt_sin.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt

lemma bj :
    AnalyticAt ℝ b9 0 := by
  have a : AnalyticAt ℝ (fun u : ℝ ↦ (sinc u)⁻¹) 0 :=
    bk.inv (by simp)
  exact a.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt
lemma gd {u : ℝ}
    (c : u ∈ Icc (-(π / 2)) (π / 2))
    (a : u ≠ 0) : sin u ≠ 0 := by
  intro b
  apply a
  exact (sin_eq_zero_iff_of_lt_of_lt
    (by linarith [c.1, j1])
    (by linarith [c.2, j1])).mp b
lemma bi {u : ℝ}
    (c : u ∈ Icc (-(π / 2)) (π / 2)) :
    AnalyticAt ℝ b9 u := by
  by_cases hu0 : u = 0
  · simpa [hu0] using bj
  have b := gd c hu0
  have a : AnalyticAt ℝ (fun x : ℝ ↦ 1 / sin x - 1 / x) u := by
    fun_prop
  apply a.congr
  filter_upwards [eventually_ne_nhds hu0,
      (continuous_sin.tendsto u) (isOpen_ne.mem_nhds b)] with x hx0 hsx
  exact (bc hx0 hsx).symm
lemma ca {u : ℝ}
    (a : u ∈ Icc (-(π / 2)) (π / 2)) :
    DifferentiableAt ℝ b9 u :=
  (bi a).differentiableAt
lemma dx {u : ℝ}
    (a : u ∈ Icc (-(π / 2)) (π / 2)) :
    HasDerivAt b9 (deriv b9 u) u :=
  (ca a).hasDerivAt
lemma bd {u : ℝ}
    (c : u ∈ Icc (-(π / 2)) (π / 2)) :
    0 ≤ b9 u * u := by
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have a : sin u < 0 := by
      rw [← neg_pos, ← sin_neg]
      exact sin_pos_of_pos_of_lt_pi (neg_pos.mpr hu0)
        (by linarith [c.1, j1])
    rw [bc hu0.ne (ne_of_lt a)]
    have b : u ≤ sin u := by
      have := sin_le (show 0 ≤ -u by linarith)
      rw [sin_neg] at this
      linarith
    rw [show (1 / sin u - 1 / u) * u =
        (u - sin u) / sin u by
      field_simp [hu0.ne, ne_of_lt a]
      ]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr b) a.le
  · simp
  · have a : 0 < sin u :=
      sin_pos_of_pos_of_lt_pi hu0 (by linarith [c.2, j1])
    rw [bc hu0.ne' (ne_of_gt a)]
    have b := sin_le hu0.le
    rw [show (1 / sin u - 1 / u) * u =
        (u - sin u) / sin u by
      field_simp [hu0.ne', ne_of_gt a]
      ]
    exact iL (sub_nonneg.mpr b) a.le
lemma c8 {u : ℝ}
    (hu : u ∈ Icc (-(π / 2)) (π / 2)) :
    0 ≤ deriv b9 u := by
  by_cases hu0 : u = 0
  · subst u
    have hd := bj.differentiableAt.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hd
    apply ge_of_tendsto hd
    have h : Icc (-(π / 2)) (π / 2) ∈ nhds (0 : ℝ) :=
      Icc_mem_nhds (by linarith [j1]) (by linarith [j1])
    have h' : Icc (-(π / 2)) (π / 2) ∈
        nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ :=
      mem_nhdsWithin_of_mem_nhds h
    filter_upwards [self_mem_nhdsWithin, h'] with x hx hxmem
    have t : x ≠ 0 := by simpa using hx
    simp only [slope, bh, sub_zero, vsub_eq_sub,
      smul_eq_mul]
    rw [show x⁻¹ * b9 x =
        (b9 x * x) / x ^ 2 by
      field_simp [t]
      ]
    exact iL (bd hxmem) (iO x)
  · have m := gd hu hu0
    have q5 : b9 =ᶠ[nhds u]
        (fun x : ℝ ↦ 1 / sin x - 1 / x) := by
      filter_upwards [eventually_ne_nhds hu0,
        (continuous_sin.tendsto u) (isOpen_ne.mem_nhds m)] with x t hsx
      exact bc t hsx
    have a := ((hasDerivAt_sin u).inv m).sub
      ((hasDerivAt_id u).inv hu0)
    have a' : HasDerivAt (fun x : ℝ ↦ 1 / sin x - 1 / x)
        (1 / u ^ 2 - cos u / sin u ^ 2) u := by
      have y : (fun x : ℝ ↦ 1 / sin x - 1 / x) =
          sin⁻¹ - id⁻¹ := by
        funext x
        simp only [one_div, Pi.sub_apply, Pi.inv_apply, id_eq]
      have w : 1 / u ^ 2 - cos u / sin u ^ 2 =
          -cos u / sin u ^ 2 - -1 / id u ^ 2 := by
        simp only [id_eq]
        ring
      rw [y, w]
      exact a
    have q : HasDerivAt b9
        (1 / u ^ 2 - cos u / sin u ^ 2) u := by
      exact q5.hasDerivAt_iff.mpr a'
    rw [q.deriv]
    have r : |u| ≤ π / 2 := (abs_le).2 hu
    have q3 : 0 ≤ cos u := cos_nonneg_of_mem_Icc hu
    have g : u ^ 2 * cos u ≤ sin u ^ 2 := by
      have n : 0 ≤ |u| := iP u
      have q1 : |u| < 2 := by
        exact iH r (by linarith [pi_lt_four])
      have s : |u| ^ 2 < (2 : ℝ) ^ 2 :=
        (sq_lt_sq₀ n (by norm_num)).2 q1
      have l : |u| ^ 2 ≤ 12 := by norm_num at s ⊢; linarith
      have z := sin_ge_sub_cube (iP u)
      have c := bX (iP u)
      rw [Real.cos_abs] at c
      have a : 0 ≤ |u| - |u| ^ 3 / 6 := by
        rw [show |u| - |u| ^ 3 / 6 = |u| * (1 - |u| ^ 2 / 6) by ring]
        exact iK n (by nlinarith [s])
      have b : |u| ≤ π := by linarith [r, j1]
      have p : 0 ≤ sin |u| :=
        sin_nonneg_of_nonneg_of_le_pi n b
      have k : (|u| - |u| ^ 3 / 6) ^ 2 ≤ sin |u| ^ 2 :=
        (sq_le_sq₀ a p).2 z
      have j := Real.abs_sin_eq_sin_abs_of_abs_le_pi b
      have d : sin |u| ^ 2 = sin u ^ 2 := by
        rw [← j, sq_abs]
      have f : |u| ^ 2 * cos u ≤
          |u| ^ 2 * (1 - |u| ^ 2 / 2 + |u| ^ 4 / 24) :=
        iC c (iO |u|)
      have q2 : 0 ≤ |u| ^ 4 * (12 - |u| ^ 2) :=
        iK (pow_nonneg n 4) (sub_nonneg.mpr l)
      have v : |u| ^ 2 * (1 - |u| ^ 2 / 2 + |u| ^ 4 / 24) ≤
          (|u| - |u| ^ 3 / 6) ^ 2 := by
        nlinarith
      rw [← sq_abs u, ← d]
      exact f.trans (v.trans k)
    have q0 : 0 < u ^ 2 * sin u ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hu0) (sq_pos_of_ne_zero m)
    rw [show 1 / u ^ 2 - cos u / sin u ^ 2 =
        (sin u ^ 2 - u ^ 2 * cos u) /
          (u ^ 2 * sin u ^ 2) by
      field_simp [hu0, m]
      ]
    exact iL (sub_nonneg.mpr g) q0.le
lemma ba :
    (∀ u ∈ Icc (-(π / 2)) (π / 2),
      HasDerivAt b9 (deriv b9 u) u) ∧
    ContinuousOn (deriv b9)
      (Icc (-(π / 2)) (π / 2)) ∧
    (∀ u ∈ Icc (-(π / 2)) (π / 2),
      0 ≤ deriv b9 u) := by
  refine ⟨fun u a ↦ dx a, ?_,
    fun u a ↦ c8 a⟩
  intro u a
  exact (bi a).deriv.continuousAt.continuousWithinAt
lemma ep :
    MonotoneOn b9
      (Icc (-(π / 2)) (π / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun u a ↦
      (bi a).continuousAt.continuousWithinAt
  · exact fun u a ↦
      (ca (interior_subset a)).differentiableWithinAt
  · intro u a
    exact c8 (interior_subset a)
@[simp] lemma bg :
    b9 (π / 2) = 1 - 2 / π := by
  rw [bc (by positivity) (by simp), sin_pi_div_two]
  field_simp [j0]

@[simp] lemma bf :
    b9 (-(π / 2)) = -(1 - 2 / π) := by
  rw [bc
      (neg_ne_zero.mpr (div_ne_zero j0 (by norm_num))) (by simp), sin_neg,
    sin_pi_div_two]
  field_simp [j0]
  ring

lemma bb :
    b9 (π / 2) -
      b9 (-(π / 2)) = 2 - 4 / π := by
  rw [bg, bf]
  ring

end

end af
namespace ad
open scoped Interval Classical
open Real Set MeasureTheory intervalIntegral ai ag af ae

def fj (n : ℕ) (I : aQ) (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2, 2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))

def fw (n : ℕ) (I : aQ) (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2, sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)

def e9 (n : ℕ) (I : aQ) (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2, b9 (x - θ) * sin ((2 * (n : ℝ)) * (x - θ))

lemma bW {n : ℕ} (l : 0 < n) {F : aH n} {I : aQ} (h : I ∈ F.base) (c : ℝ) :
    cos (2 * (n : ℝ) * (I.2 + c)) = cos (2 * (n : ℝ) * (I.1 + c)) := by
  obtain ⟨a, b, j, g⟩ := F.ip I h
  have f : (n : ℝ) ≠ 0 := by positivity
  have d (k : ℤ) : 2 * (n : ℝ) * ((k : ℝ) * π / n + c) = 2 * (n : ℝ) * c + (k : ℝ) * (2 * π) := by
    field_simp [f]; ring
  rw [j, g, d a, d b, cos_add_int_mul_two_pi, cos_add_int_mul_two_pi]
lemma gB {n : ℕ} (p : 0 < n) {F : aH n} {S : Finset aQ}
    (l : S ⊆ F.base) {f : aQ → ℝ} {g : ℝ → ℝ} {a b B : ℝ} (q : 0 ≤ B)
    (c : ∀ I ∈ S, a ≤ I.1 ∧ I.2 ≤ b) (d : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → g x ≤ g y)
    (k : ∀ I ∈ S, f I ≤ (g I.2 - g I.1) / n) (m : a ≤ b → g b - g a ≤ B) :
    ∑ I ∈ S, f I ≤ B / n := by
  by_cases hE : S = ∅
  · rw [hE, sum_empty]; positivity
  · obtain ⟨I0, h⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    have j : a ≤ b := (c I0 h).1.trans ((F.ib I0 (l h)).trans (c I0 h).2)
    exact (sum_le_sum k).trans <| by
      rw [← Finset.sum_div]
      exact iE ((cn S g a b (fun I hI ↦ F.iA I (l hI)) j c
        ((bp p F).mono l) d).trans (m j)) (Nat.cast_nonneg n)
lemma gv {n : ℕ} (t : 0 < n) (F : aH n) {θ : ℝ} (_hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ Finset.univ.filter (fun I : ↥F.base ↦ ¬aN n θ I.1), |fj n I.1 θ| ≤ 2 / π := by
  have w : (0 : ℝ) < n := by exact_mod_cast t
  have q8 : 0 < π / (n : ℝ) := iM j1 w
  have q0 : ∑ I ∈ Finset.univ.filter (fun I : ↥F.base ↦ ¬aN n θ I.1), |fj n I.1 θ| =
      ∑ I ∈ F.base.filter (fun I ↦ ¬aN n θ I), |fj n I θ| :=
    Finset.sum_bij (fun I _ ↦ I.1) (fun I c ↦ j7.mpr ⟨I.2, (j7.mp c).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun J hJ ↦ ⟨⟨J, (j7.mp hJ).1⟩, j7.mpr ⟨Finset.mem_univ _, (j7.mp hJ).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [q0]
  let D := F.base.filter (fun I ↦ ¬aN n θ I)
  let L := D.filter (fun I ↦ I.2 ≤ θ); let R := D.filter (fun I ↦ ¬I.2 ≤ θ)
  have d : ∀ {I : aQ}, I ∈ D →
      (I.2 ≤ θ → I.2 ≤ θ - π / n ∧ |fj n I θ| ≤ ((θ - I.2)⁻¹ - (θ - I.1)⁻¹) / n) ∧
      (¬I.2 ≤ θ → θ + π / n ≤ I.1 ∧ |fj n I θ| ≤ ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) / n) := fun {I} hID ↦ by
    have c := (j7.mp hID).1; have j : π / n ≤ dU θ I := not_lt.mp (j7.mp hID).2
    have f := F.ib I c
    have k (h0 : ∀ u ∈ Icc (I.1 - θ) (I.2 - θ), u ≠ 0) :
        |fj n I θ| ≤ |(I.2 - θ)⁻¹ - (I.1 - θ)⁻¹| / n := by
      have hr : fj n I θ = ∫ u in (I.1 - θ)..(I.2 - θ), u⁻¹ * sin (2 * (n : ℝ) * u) := by
        rw [fj, ← integral_comp_sub_right (fun u ↦ u⁻¹ * sin (2 * (n : ℝ) * u)) θ]
        refine intervalIntegral.integral_congr fun x z ↦ ?_
        rw [uIcc_of_le f] at z
        have r := h0 (x - θ) ⟨iU z.1 θ, iU z.2 θ⟩
        rw [iX (mul_ne_zero (by positivity) r)]; field_simp [r]
      rw [hr]
      exact aX (h := Inv.inv) (h' := fun u ↦ -(u ^ 2)⁻¹)
        t (iU f θ) (fun u m ↦ hasDerivAt_inv (h0 u m))
        (ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2) fun u m ↦ pow_ne_zero 2 (h0 u m)))
        (fun _ _ ↦ neg_nonpos.mpr (by positivity)) (by simpa [sub_eq_add_neg] using bW t c (-θ))
    refine ⟨fun q5 ↦ ?_, fun q2 ↦ ?_⟩
    · have v : π / n ≤ θ - I.2 := by rwa [dW f q5] at j
      refine ⟨by linarith, (k fun u m ↦ by linarith [m.2]).trans_eq ?_⟩
      congr 1
      rw [show (I.2 - θ)⁻¹ - (I.1 - θ)⁻¹ = -((θ - I.2)⁻¹ - (θ - I.1)⁻¹) by
        rw [show I.2 - θ = -(θ - I.2) by ring, show I.1 - θ = -(θ - I.1) by ring, inv_neg, inv_neg]; ring,
        abs_neg, iF (sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith)))]
    · have q6 : θ < I.1 := iV fun hc ↦ by
        have s : aG I θ := ⟨hc, (iV q2).le⟩
        rw [dX s] at j; linarith
      have v : π / n ≤ I.1 - θ := by rwa [dV f q6.le] at j
      refine ⟨by linarith, (k fun u m ↦ by linarith [m.1]).trans_eq ?_⟩
      congr 1; rw [iS, iF (sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith)))]
  have q : (n / π) / (n : ℝ) = 1 / π := by field_simp [j0, w.ne']
  have hL : ∑ I ∈ L, |fj n I θ| ≤ 1 / π :=
    (gB t (fun I c ↦ (j7.mp (j7.mp c).1).1) (B := n / π) (by positivity)
      (g := fun x ↦ (θ - x)⁻¹) (a := 0) (b := θ - π / n)
      (fun I c ↦ ⟨(F.io I (j7.mp (j7.mp c).1).1).1, ((d (j7.mp c).1).1 (j7.mp c).2).1⟩)
      (fun x _ y hy hxy ↦ inv_anti₀ (by linarith [hy.2]) (by linarith))
      (fun I c ↦ ((d (j7.mp c).1).1 (j7.mp c).2).2)
      (fun q4 ↦ by
        have h1 : (θ - (θ - π / n))⁻¹ = n / π := by field_simp [j0]; ring
        have h2 : 0 ≤ (θ - 0)⁻¹ := inv_nonneg.mpr (by linarith)
        linarith)).trans_eq q
  have hR : ∑ I ∈ R, |fj n I θ| ≤ 1 / π :=
    (gB t (fun I c ↦ (j7.mp (j7.mp c).1).1) (B := n / π) (by positivity)
      (g := fun x ↦ -(x - θ)⁻¹) (a := θ + π / n) (b := π / 2)
      (fun I c ↦ ⟨((d (j7.mp c).1).2 (j7.mp c).2).1, (F.io I (j7.mp (j7.mp c).1).1).2⟩)
      (fun x z y _ hxy ↦ neg_le_neg (inv_anti₀ (by linarith [z.1]) (by linarith)))
      (fun I c ↦ by simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using ((d (j7.mp c).1).2 (j7.mp c).2).2)
      (fun q4 ↦ by
        have h1 : (θ + π / n - θ)⁻¹ = n / π := by field_simp [j0]; ring
        have h2 : 0 ≤ (π / 2 - θ)⁻¹ := inv_nonneg.mpr (by linarith)
        linarith)).trans_eq q
  have p : D = L ∪ R := by ext I; simp only [L, R, Finset.mem_union, mem_filter]; tauto
  have l : Disjoint L R := Finset.disjoint_left.mpr fun I h1 h2 ↦ (j7.mp h2).2 (j7.mp h1).2
  change ∑ I ∈ D, |fj n I θ| ≤ 2 / π; rw [p, sum_union l]; exact (add_le_add hL hR).trans_eq (by ring)
lemma gz {n : ℕ} (hn : 4096 ≤ n) (F : aH n) {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I : ↥F.base, |fw n I.1 θ| ≤ 2 / ((n : ℝ) * sin (100 * π / n)) + 12 * π / n := by
  have p : 0 < n := iG (by norm_num) hn
  have q2 : (0 : ℝ) < n := by exact_mod_cast p
  let η : ℝ := 100 * π / n
  have hηp : 0 < η := by positivity
  have hηh : η ≤ π / 4 := by
    have : (4096 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [η]; rw [div_le_div_iff₀ q2 (by norm_num)]; nlinarith [j1]
  have c {u : ℝ} (m : u ∈ Icc η (π - η)) : 0 < sin u :=
    sin_pos_of_pos_of_lt_pi (hηp.trans_le m.1) (m.2.trans_lt (by linarith))
  have hsη : 0 < sin η := c ⟨le_rfl, by linarith⟩
  have l {I : aQ} (d : I ∈ F.base) {x : ℝ} (s : x ∈ Icc I.1 I.2) : x + θ ∈ Icc η (π - η) :=
    ⟨by linarith [s.1, (F.h7 _ d).1, hθ.1], by linarith [s.2, (F.h7 _ d).2, hθ.2]⟩
  have q7 (I : aQ) : fw n I θ = ∫ u in (I.1 + θ)..(I.2 + θ), (sin u)⁻¹ * sin (2 * (n : ℝ) * u) := by
    rw [fw, ← integral_comp_add_right (fun u ↦ (sin u)⁻¹ * sin (2 * (n : ℝ) * u)) θ]
    exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring
  have r {u : ℝ} (m : u ∈ Icc η (π - η)) : HasDerivAt (fun t ↦ (sin t)⁻¹) (-cos u / (sin u) ^ 2) u :=
    (hasDerivAt_sin u).inv (c m).ne'
  have q (a b : ℝ) (q9 : Icc a b ⊆ Icc η (π - η)) : ContinuousOn (fun u ↦ -cos u / (sin u) ^ 2) (Icc a b) :=
    continuous_cos.neg.continuousOn.div (continuous_sin.pow 2).continuousOn fun u m ↦ pow_ne_zero 2 (c (q9 m)).ne'
  have j {I : aQ} (d : I ∈ F.base) : Icc (I.1 + θ) (I.2 + θ) ⊆ Icc η (π - η) := fun u m ↦ by
    simpa using l d (x := u - θ) ⟨by linarith [m.1], by linarith [m.2]⟩
  let L := F.base.filter (fun I ↦ I.2 ≤ π / 2 - θ)
  let R := F.base.filter (fun I ↦ π / 2 - θ ≤ I.1)
  let C := F.base.filter (fun I ↦ I.1 < π / 2 - θ ∧ π / 2 - θ < I.2)
  have q4 : (sin η)⁻¹ / (n : ℝ) = 1 / ((n : ℝ) * sin η) := by field_simp [q2.ne', hsη.ne']
  have hL : ∑ I ∈ L, |fw n I θ| ≤ 1 / ((n : ℝ) * sin η) :=
    (gB p (fun I d ↦ (j7.mp d).1) (B := (sin η)⁻¹) (by positivity)
      (g := fun x ↦ -(sin (x + θ))⁻¹) (a := η) (b := π / 2 - θ)
      (fun I d ↦ ⟨(F.h7 I (j7.mp d).1).1, (j7.mp d).2⟩)
      (fun x s y hy qa ↦ neg_le_neg (inv_anti₀ (c ⟨by linarith [s.1, hθ.1], by linarith [s.2]⟩)
        (iW (by linarith [s.1, hθ.1]) (by linarith [hy.2]) (by linarith))))
      (fun I hIL ↦ by
        have d := (j7.mp hIL).1; have qb := (j7.mp hIL).2; have k := F.ib I d
        rw [q7 I]
        have hb := aX p (by linarith : I.1 + θ ≤ I.2 + θ)
          (fun u m ↦ r (j d m)) (q _ _ (j d))
          (fun u m ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cos_nonneg_of_mem_Icc
            ⟨by linarith [(j d m).1], by linarith [m.2]⟩)) (iO _)) (bW p d θ)
        have hm : sin (I.1 + θ) ≤ sin (I.2 + θ) :=
          iW (by linarith [(l d ⟨le_rfl, k⟩).1]) (by linarith) (by linarith)
        rw [iS, iF (sub_nonneg.mpr (inv_anti₀ (c (l d ⟨le_rfl, k⟩)) hm))] at hb
        simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hb)
      (fun z ↦ by
        have qd := inv_anti₀ hsη (iW (y := η + θ) (by linarith) (by linarith [z]) (by linarith [hθ.1]))
        have w : (0 : ℝ) ≤ (sin (π / 2 - θ + θ))⁻¹ := by rw [sub_add_cancel, sin_pi_div_two]; norm_num
        linarith)).trans_eq q4
  have hR : ∑ I ∈ R, |fw n I θ| ≤ 1 / ((n : ℝ) * sin η) :=
    (gB p (fun I d ↦ (j7.mp d).1) (B := (sin η)⁻¹) (by positivity)
      (g := fun x ↦ (sin (x + θ))⁻¹) (a := π / 2 - θ) (b := π / 2 - η)
      (fun I d ↦ ⟨(j7.mp d).2, (F.h7 I (j7.mp d).1).2⟩)
      (fun x s y hy qa ↦ inv_anti₀ (c ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩) (by
        rw [← sin_pi_sub (y + θ), ← sin_pi_sub (x + θ)]
        exact iW (by linarith [hy.2, hθ.2]) (by linarith [s.1]) (by linarith)))
      (fun I hIR ↦ by
        have d := (j7.mp hIR).1; have qb := (j7.mp hIR).2; have k := F.ib I d
        rw [q7 I]
        have hb := aW p (by linarith : I.1 + θ ≤ I.2 + θ)
          (fun u m ↦ r (j d m)) (q _ _ (j d))
          (fun u m ↦ iL (neg_nonneg.mpr (by
            have := cos_nonneg_of_mem_Icc (x := π - u) ⟨by linarith [(j d m).2], by linarith [m.1]⟩
            rw [Real.cos_pi_sub] at this; linarith)) (iO _)) (bW p d θ)
        have ha : sin (I.2 + θ) ≤ sin (I.1 + θ) := by
          rw [← sin_pi_sub (I.2 + θ), ← sin_pi_sub (I.1 + θ)]
          exact iW (by linarith [(l d ⟨k, le_rfl⟩).2]) (by linarith) (by linarith)
        rwa [iF (sub_nonneg.mpr (inv_anti₀ (c (l d ⟨k, le_rfl⟩)) ha))] at hb)
      (fun z ↦ by
        have qe : sin η ≤ sin (π / 2 - η + θ) := by
          rw [← sin_pi_sub (π / 2 - η + θ)]
          exact iW (by linarith) (by linarith [z]) (by linarith [hθ.2])
        have qd := inv_anti₀ hsη qe
        have w : (0 : ℝ) ≤ (sin (π / 2 - θ + θ))⁻¹ := by rw [sub_add_cancel, sin_pi_div_two]; norm_num
        linarith)).trans_eq q4
  have hC : ∑ I ∈ C, |fw n I θ| ≤ 12 * π / n := by
    have q1 : C.card ≤ 1 := Finset.card_le_one.mpr fun I d J hJ ↦ by
      by_contra hne
      rcases bp p F (j7.mp d).1 (j7.mp hJ).1 hne with h | h <;>
        linarith [(j7.mp d).2.1, (j7.mp d).2.2, (j7.mp hJ).2.1, (j7.mp hJ).2.2]
    have q8 : ∀ I ∈ C, |fw n I θ| ≤ 12 * π / n := fun I hIC ↦ by
      have d := (j7.mp hIC).1; have k := F.ib I d; have v := F.iB I d
      have h6 : 6 * π / (n : ℝ) ≤ π / 3 := by
        have : (4096 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_div_iff₀ q2 (by norm_num)]; nlinarith [j1]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := I.1) (b := I.2) (C := 2)
        (f := fun x ↦ sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)) fun x s ↦ by
        rw [uIoc_of_le k] at s
        have qm : (1 / 2 : ℝ) ≤ sin (x + θ) := by
          rw [← Real.sin_pi_div_six]
          rcases le_total (x + θ) (π / 2) with hl | hr
          · exact iW (by linarith [j1]) hl (by linarith [s.1, (j7.mp hIC).2.2, v, h6])
          · rw [← sin_pi_sub (x + θ)]
            exact iW (by linarith [j1]) (by linarith) (by linarith [s.2, (j7.mp hIC).2.1, v, h6])
        rw [iZ, abs_div, abs_of_pos (a := sin (x + θ)) (by linarith), iN (by linarith)]
        linarith [abs_sin_le_one ((2 * n : ℕ) * (x + θ))]
      rw [iZ, iF (sub_nonneg.mpr k)] at hb
      exact hb.trans ((iC v (by norm_num)).trans_eq (by ring))
    exact (sum_le_sum q8).trans (by
      simpa using iD (show (C.card : ℝ) ≤ 1 by exact_mod_cast q1) (by positivity : (0 : ℝ) ≤ 12 * π / n))
  have q3 : F.base = L ∪ R ∪ C := by
    ext I; simp only [L, R, C, Finset.mem_union, mem_filter]
    constructor
    · intro d; by_cases h1 : I.2 ≤ π / 2 - θ
      · exact Or.inl (Or.inl ⟨d, h1⟩)
      · by_cases w : π / 2 - θ ≤ I.1
        · exact Or.inl (Or.inr ⟨d, w⟩)
        · exact Or.inr ⟨d, iV w, iV h1⟩
    · rintro ((h | h) | h) <;> exact h.1
  have q6 : Disjoint L R := Finset.disjoint_left.mpr fun I h1 w ↦ by
    linarith [(j7.mp h1).2, (j7.mp w).2, F.iA I (j7.mp h1).1]
  have qf : Disjoint (L ∪ R) C := Finset.disjoint_left.mpr fun I h1 w ↦ by
    rcases Finset.mem_union.mp h1 with h | h <;> linarith [(j7.mp h).2, (j7.mp w).2.1, (j7.mp w).2.2]
  rw [← sum_subtype F.base (by simp) (fun I ↦ |fw n I θ|), q3, sum_union qf, sum_union q6]
  dsimp [η] at hL hR; exact (add_le_add (add_le_add hL hR) hC).trans_eq (by ring)
lemma gA {n : ℕ} (r : 4096 ≤ n) (F : aH n) {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I : ↥F.base, |e9 n I.1 θ| ≤ (2 - 4 / π) / n := by
  have f : 0 < n := iG (by norm_num) r
  rw [← sum_subtype F.base (by simp) (fun I ↦ |e9 n I θ|)]
  refine gB f (Subset.refl _) (B := 2 - 4 / π) (by have : 4 / π ≤ 2 := (iN j1).2 (by linarith [pi_gt_three]); linarith)
    (g := fun x ↦ b9 (x - θ)) (a := 0) (b := π / 2) (fun I hI ↦ F.io I hI)
    (fun x p y m q ↦ ep ⟨by linarith [p.1, hθ.2], by linarith [p.2, hθ.1]⟩
      ⟨by linarith [m.1, hθ.2], by linarith [m.2, hθ.1]⟩ (by linarith))
    (fun I hI ↦ by
      have d := F.ib I hI; have l := F.io I hI
      rw [e9, integral_comp_sub_right (fun u ↦ b9 u * sin (2 * (n : ℝ) * u)) θ]
      have c : Icc (I.1 - θ) (I.2 - θ) ⊆ Icc (-(π / 2)) (π / 2) := fun u h ↦
        ⟨by linarith [h.1, l.1, hθ.2], by linarith [h.2, l.2, hθ.1]⟩
      have j := ba
      have k := aW f (iU d θ)
        (fun u h ↦ j.1 u (c h)) (j.2.1.mono c) (fun u h ↦ j.2.2 u (c h))
        (by simpa [sub_eq_add_neg] using bW f hI (-θ))
      rwa [iF (sub_nonneg.mpr (ep (c ⟨le_rfl, iU d θ⟩)
        (c ⟨iU d θ, le_rfl⟩) (iU d θ)))] at k)
    (fun _ ↦ by
      have s := ep ⟨by linarith [hθ.2, j1], by linarith [hθ.1]⟩ ⟨by linarith [j1], le_rfl⟩ (by linarith [hθ.1] : π / 2 - θ ≤ π / 2)
      have k := ep ⟨le_rfl, by linarith [j1]⟩ ⟨by linarith [hθ.2], by linarith [hθ.1, j1]⟩ (by linarith [hθ.2] : -(π / 2) ≤ 0 - θ)
      linarith [bb])
lemma fv {n : ℕ} (w : 0 < n) (F : aH n) {I : aQ} (q : I ∈ F.base)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    (∫ x in I.1..I.2, (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) - sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ))) =
      fj n I θ + e9 n I θ - fw n I θ := by
  have a := F.ib I q; have s := F.h7 I q; have k := F.io I q
  have hηp : (0 : ℝ) < 100 * π / n := by positivity
  let l (x : ℝ) := 2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))
  let j (x : ℝ) := b9 (x - θ) * sin (2 * (n : ℝ) * (x - θ))
  have d : ContinuousOn l (Icc I.1 I.2) :=
    (continuous_const.mul (continuous_sinc.comp (continuous_const.mul (continuous_sub_right θ)))).continuousOn
  have g : ContinuousOn j (Icc I.1 I.2) :=
    (ContinuousOn.comp (fun u t ↦ (ca t).continuousAt.continuousWithinAt)
      (continuous_sub_right θ).continuousOn (fun x b ↦ ⟨by linarith [b.1, k.1, hθ.2], by linarith [b.2, k.2, hθ.1]⟩)).mul
      (continuous_sin.comp (continuous_const.mul (continuous_sub_right θ))).continuousOn
  have f : ContinuousOn (fun x ↦ l x + j x) (Icc I.1 I.2) := d.add g
  have r : ContinuousOn (fun x ↦ sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)) (Icc I.1 I.2) :=
    (continuous_sin.comp (continuous_const.mul (continuous_add_const θ))).continuousOn.div
      (continuous_sin.comp (continuous_add_const θ)).continuousOn fun x b ↦
        (sin_pos_of_pos_of_lt_pi (by linarith [b.1, s.1, hθ.1, hηp]) (by linarith [b.2, s.2, hθ.2, hηp])).ne'
  have p : ∀ᵐ x ∂volume, x ∈ uIoc I.1 I.2 → sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) - sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ) =
      (l x + j x) - sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ) := by
    have m : ∀ᵐ x ∂volume, x ≠ θ := ae_iff.mpr (measure_mono_null (fun x b ↦ by simpa using b) (measure_singleton θ))
    filter_upwards [m] with x hxt b
    rw [uIoc_of_le a] at b
    have c : x - θ ≠ 0 := sub_ne_zero.mpr hxt
    have h : sin (x - θ) ≠ 0 := gd ⟨by linarith [b.1, k.1, hθ.2], by linarith [b.2, k.2, hθ.1]⟩ c
    have v : 2 * (n : ℝ) * (x - θ) ≠ 0 := mul_ne_zero (by positivity) c
    dsimp [l, j]; rw [show ((2 * n : ℕ) : ℝ) * (x - θ) = 2 * (n : ℝ) * (x - θ) by push_cast; ring,
      iX v, bc c h]; field_simp [c, h]; ring
  rw [intervalIntegral.integral_congr_ae p,
    intervalIntegral.integral_sub (f.intervalIntegrable_of_Icc a) (r.intervalIntegrable_of_Icc a),
    intervalIntegral.integral_add (d.intervalIntegrable_of_Icc a) (g.intervalIntegrable_of_Icc a)]; rfl
lemma cj {n : ℕ} (g : 4096 ≤ n) (F : aH n) (α : ↥F.base → ℝ) (hα : a5.aL α)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    |gD F α θ / (K * sqrt n) - ∑ I ∈ eu F θ, α I * fj n I.1 θ| ≤ 2 / 3 := by
  have c : 0 < n := iG (by norm_num) g
  have m : (4096 : ℝ) ≤ n := by exact_mod_cast g
  have b : (0 : ℝ) < n := by linarith
  have hα1 (I : ↥F.base) : |α I| = 1 := by rcases hα I with h | h <;> simp [h]
  rw [ah.gF c F α hθ]
  let S := Finset.univ.filter (fun I : ↥F.base ↦ ¬aN n θ I.1)
  have d : (∑ I : ↥F.base, α I * ∫ x in I.1.1..I.1.2,
        (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) - sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ))) -
      ∑ I ∈ eu F θ, α I * fj n I.1 θ =
      (∑ I ∈ S, α I * fj n I.1 θ) + (∑ I : ↥F.base, α I * e9 n I.1 θ) - (∑ I : ↥F.base, α I * fw n I.1 θ) := by
    simp_rw [fv c F (Subtype.property _) hθ, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    have u : (∑ I : ↥F.base, α I * fj n I.1 θ) =
        (∑ I ∈ eu F θ, α I * fj n I.1 θ) + (∑ I ∈ S, α I * fj n I.1 θ) :=
      (Finset.sum_filter_add_sum_filter_not univ (fun I : ↥F.base ↦ aN n θ I.1) _).symm
    linarith
  rw [d]
  have a (s : Finset ↥F.base) (f : ↥F.base → ℝ) : |∑ I ∈ s, α I * f I| ≤ ∑ I ∈ s, |f I| :=
    (iY _ _).trans_eq (sum_congr rfl fun I _ ↦ by rw [iT, hα1 I, one_mul])
  have l : |(∑ I ∈ S, α I * fj n I.1 θ) + (∑ I : ↥F.base, α I * e9 n I.1 θ) - (∑ I : ↥F.base, α I * fw n I.1 θ)| ≤
      2 / π + 2 / ((n : ℝ) * sin (100 * π / n)) + 12 * π / n + (2 - 4 / π) / n := by
    linarith [abs_sub ((∑ I ∈ S, α I * fj n I.1 θ) + (∑ I : ↥F.base, α I * e9 n I.1 θ)) (∑ I : ↥F.base, α I * fw n I.1 θ),
      iR (∑ I ∈ S, α I * fj n I.1 θ) (∑ I : ↥F.base, α I * e9 n I.1 θ),
      a S (fun I ↦ fj n I.1 θ), a univ (fun I ↦ e9 n I.1 θ), a univ (fun I ↦ fw n I.1 θ),
      gv c F hθ, gA g F hθ, gz g F hθ]
  let x := 100 * π / n
  have j : 0 < x := by positivity
  have p : x ≤ 1 / 10 := by dsimp [x]; rw [iN b]; nlinarith [pi_lt_four]
  have k : 300 ≤ (n : ℝ) * sin x :=
    (by nlinarith [pi_gt_d2] : (300 : ℝ) ≤ 99 * π).trans ((by dsimp [x]; field_simp [b.ne'] : (99 : ℝ) * π = (n : ℝ) * (99 / 100 * x)).trans_le
      (iC (by nlinarith [sin_ge_sub_cube j.le, iO x]) b.le))
  have r : 2 / ((n : ℝ) * sin x) ≤ 1 / 150 := (iN (by linarith)).2 (by linarith)
  have t : 2 / π ≤ 100 / 157 := (iN j1).2 (by nlinarith [pi_gt_d2])
  have v : 12 * π / (n : ℝ) ≤ 189 / 20480 := (iN b).2 (by nlinarith [pi_lt_d2])
  have q : (2 - 4 / π) / (n : ℝ) ≤ 1 / 2048 := (iN b).2 (by have : (0 : ℝ) ≤ 4 / π := iL (by norm_num) pi_pos.le; nlinarith)
  linarith
def e3 {n : ℕ} (hn : 4096 ≤ n) (F : aH n) (α : ↥F.base → ℝ)
    (hα : a5.aL α) : ai.ad F α := by
  have j : 0 < n := iG (by norm_num) hn
  let c (θ : ℝ) := gD F α θ / (K * sqrt n)
  have hα1 (I : ↥F.base) : |α I| = 1 := by rcases hα I with h | h <;> simp [h]
  have r (I : ↥F.base) : ∃ a b : ℤ, a < b ∧ I.1.1 = (a : ℝ) * π / n ∧ I.1.2 = (b : ℝ) * π / n := by
    obtain ⟨a, b, l, p⟩ := F.ip I.1 I.2
    refine ⟨a, b, ?_, l, p⟩
    have q5 := F.iA I.1 I.2; rw [l, p] at q5
    exact_mod_cast (by have : 0 < π / (n : ℝ) := iM j1 (by exact_mod_cast j)
                       nlinarith [show (a : ℝ) * π / n = (a : ℝ) * (π / n) by ring, show (b : ℝ) * π / n = (b : ℝ) * (π / n) by ring] : (a : ℝ) < b)
  have s {I : aQ} (d : I ∈ F.base) {θ : ℝ} (hθI : aG I θ) :
      fj n I θ ∈ Icc (4 / 3 : ℝ) 4 ∧ |∑ J ∈ eu F θ, α J * fj n J.1 θ| = fj n I θ := by
    obtain ⟨a, b, y, l, p⟩ := r ⟨I, d⟩
    have l' : I.1 = (a : ℝ) * π / n := l; have p' : I.2 = (b : ℝ) * π / n := p
    have k : fj n I θ ∈ Icc (4 / 3 : ℝ) 4 := by
      simpa only [fj, l', p'] using al.ft n j a b y
        (by rw [← l', ← p']; exact F.iB I d) (by change θ ∈ Icc I.1 I.2 at hθI; simpa only [← l', ← p'] using hθI)
    exact ⟨k, by rw [gy j F d hθI, iT, hα1 ⟨I, d⟩, one_mul, iF (by linarith [k.1])]⟩
  have q : (∀ θ ∈ Icc 0 (π / 2), aI F θ → 2 / 3 ≤ |c θ|) ∧ (∀ θ ∈ Icc 0 (π / 2), |c θ| ≤ 14 / 3) := by
    refine ⟨fun θ hθ hd ↦ ?_, fun θ hθ ↦ ?_⟩
    · obtain ⟨I, hθI, _⟩ := cO j F hθ hd
      obtain ⟨k, q8⟩ := s I.2 hθI
      have m := abs_sub_abs_le_abs_sub (∑ J ∈ eu F θ, α J * fj n J.1 θ) (c θ)
      rw [iS] at m; dsimp [c] at m ⊢; linarith [cj hn F α hα hθ, k.1]
    · have q6 : |∑ J ∈ eu F θ, α J * fj n J.1 θ| ≤ 4 := by
        by_cases hin : aD F θ
        · obtain ⟨I, d, hθI⟩ := hin; exact ((s d hθI).2).trans_le (s d hθI).1.2
        · have h2 := b3 j F hin (by norm_num : (0 : ℝ) ≤ 2)
            (fun J ↦ α J * fj n J.1 θ) fun J hJ ↦ by
              rw [iT, hα1 J, one_mul]
              obtain ⟨a, b, y, l, p⟩ := r J
              have t : aN n θ J.1 := by simpa only [eu, mem_filter, Finset.mem_univ, true_and] using hJ
              have v : ¬aG J.1 θ := fun g ↦ hin ⟨J.1, J.2, g⟩
              rw [aG, mem_Icc] at v
              have w : (θ ≤ (a : ℝ) * π / n ∧ (a : ℝ) * π / n - θ ≤ π / n) ∨
                  ((b : ℝ) * π / n ≤ θ ∧ θ - (b : ℝ) * π / n ≤ π / n) := by
                rcases not_and_or.mp v with hl | hr
                · left; have h1 : θ ≤ J.1.1 := (iV hl).le
                  rw [aN, dV (F.ib J.1 J.2) h1] at t; rw [← l]; exact ⟨h1, t.le⟩
                · right; have h1 : J.1.2 ≤ θ := (iV hr).le
                  rw [aN, dW (F.ib J.1 J.2) h1] at t; rw [← p]; exact ⟨h1, t.le⟩
              simpa only [fj, l, p] using al.fu n j a b y
                (by rw [← l, ← p]; exact F.iB J.1 J.2) w
          linarith
      have m := iR (∑ J ∈ eu F θ, α J * fj n J.1 θ) (c θ - ∑ J ∈ eu F θ, α J * fj n J.1 θ)
      rw [add_sub_cancel] at m; dsimp [c] at *; linarith [cj hn F α hα hθ]
  have q1 : (∀ θ, aI F θ → 2 / 3 ≤ |c θ|) ∧ (∀ θ, |c θ| ≤ 14 / 3) := by
    refine ⟨fun θ hd ↦ ?_, fun θ ↦ ?_⟩
    · obtain ⟨I, d, g | g | g | g⟩ := hd
      · exact q.1 θ ⟨(F.io I d).1.trans g.1, g.2.trans (F.io I d).2⟩ ⟨I, d, Or.inl g⟩
      · simpa only [c, gD, fd, abs_div, abs_neg] using
          q.1 (-θ) ⟨(F.io I d).1.trans g.1, g.2.trans (F.io I d).2⟩ ⟨I, d, Or.inl g⟩
      · simpa only [c, gD, fe, abs_div] using
          q.1 (π - θ) ⟨(F.io I d).1.trans g.1, g.2.trans (F.io I d).2⟩ ⟨I, d, Or.inl g⟩
      · rw [show θ = (θ - π) + π by ring]
        simpa only [c, gD, fc, abs_div, abs_neg] using
          q.1 (θ - π) ⟨(F.io I d).1.trans g.1, g.2.trans (F.io I d).2⟩ ⟨I, d, Or.inl g⟩
    · obtain ⟨θ', hθ', heq⟩ := cQ n (dj F α) θ
      have hq := q.2 θ' hθ'; simp only [c, gD, abs_div] at hq ⊢; rwa [heq]
  let u (θ : ℝ) : ℝ := min 4 (max (if aI F θ then 4 / 3 else 0) |c θ|)
  let z (θ : ℝ) : ℝ := if 0 ≤ c θ then u θ else -u θ
  have q2 (θ : ℝ) : 0 ≤ u θ := le_min (by norm_num) (le_max_of_le_right (iP _))
  have f (θ : ℝ) : |z θ| = u θ := by dsimp [z]; split_ifs <;> simp [iF (q2 θ)]
  refine ⟨z, fun θ ↦ c θ - z θ, fun θ ↦ ?_,
    fun θ hd ↦ by rw [f]; exact le_min (by norm_num) (by simp only [if_pos hd]; exact le_max_left _ _),
    fun θ ↦ by rw [f]; exact min_le_left _ _, fun θ ↦ ?_⟩
  · have q3 : K * sqrt n ≠ 0 := mul_ne_zero (by norm_num [K]) (sqrt_pos.2 (by exact_mod_cast j)).ne'
    rw [add_sub_cancel]; dsimp [c]; rw [mul_comm, div_mul_cancel₀ _ q3]
  · have x : |c θ - z θ| = |(|c θ|) - u θ| := by
      dsimp [z]; split_ifs with hv
      · rw [iF hv]
      · rw [abs_of_neg (iV hv), sub_neg_eq_add, show c θ + u θ = -(-c θ - u θ) by ring, abs_neg]
    rw [x]; dsimp [u]; have hu := q1.2 θ; have l := iP (c θ)
    by_cases hd : aI F θ
    · have hl := q1.1 θ hd; rw [if_pos hd, abs_le]
      constructor
      · have h1 : min 4 (max (4 / 3) |c θ|) ≤ max (4 / 3) |c θ| := min_le_right _ _
        rcases max_choice (4 / 3 : ℝ) |c θ| with h | h <;> linarith
      · rcases min_choice (4 : ℝ) (max (4 / 3) |c θ|) with h | h
        · linarith
        · have : |c θ| ≤ max (4 / 3) |c θ| := le_max_right _ _; linarith
    · rw [if_neg hd, max_eq_right l, abs_le]
      constructor
      · have : min (4 : ℝ) |c θ| ≤ |c θ| := min_le_right _ _; linarith
      · rcases min_choice (4 : ℝ) |c θ| with h | h <;> linarith
end ad

end

section

namespace ai

open scoped Interval
open Set

section

def fB (n : ℕ) : ℕ := 16 * n

def fA (n : ℕ) (g : Fin (fB n)) : ℝ :=
  (2 * (g : ℕ) + 1 : ℕ) * π / (64 * n)

def fD (l : ℕ) : ℝ :=
  14 * sqrt ((9 + l : ℕ) * log 2)

@[simp] lemma fC (n : ℕ) : fB n = 16 * n := rfl

lemma fF (l : ℕ) : 0 ≤ fD l :=
  iK (by norm_num) (iI _)

lemma fG (l : ℕ) :
    (fD l) ^ 2 = 196 * ((9 + l : ℕ) * log 2) := by
  rw [fD, mul_pow, iJ]
  · norm_num
  · exact iK (by positivity) (log_nonneg (by norm_num))

lemma d3 (l : ℕ) :
    exp (-(fD l) ^ 2 / 196) =
      (1 / 2 : ℝ) ^ (9 + l) := by
  rw [fG]
  have a :
      -(196 * (((9 + l : ℕ) : ℝ) * log 2)) / 196 =
        -(((9 + l : ℕ) : ℝ) * log 2) := by ring
  rw [a]
  calc
    exp (-(((9 + l : ℕ) : ℝ) * log 2)) =
        exp (((9 + l : ℕ) : ℝ) * (-log 2)) := by ring_nf
    _ = exp (-log 2) ^ (9 + l) := Real.exp_nat_mul _ _
    _ = (1 / 2 : ℝ) ^ (9 + l) := by
      rw [Real.exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
lemma gw (n : ℕ) :
    (∑ l : Fin n, exp (-(fD l) ^ 2 / 196)) ≤
      (1 / 256 : ℝ) := by
  simp_rw [d3]
  calc
    (∑ l : Fin n, (1 / 2 : ℝ) ^ (9 + (l : ℕ))) =
        (1 / 512 : ℝ) * ∑ l : Fin n, (1 / 2 : ℝ) ^ (l : ℕ) := by
          simp_rw [pow_add]
          norm_num
          rw [mul_sum]
    _ ≤ (1 / 512 : ℝ) * 2 := by
      apply iC _ (by norm_num)
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_geometric_two_le n
    _ = 1 / 256 := by norm_num

lemma fE (l : ℕ) :
    fD l + 30 ≤ 65 + 2 * l := by
  have b : (2 : ℝ) < exp (25 / 36) := by
    refine iG ?_
      (Real.sum_le_exp_of_nonneg (x := (25 / 36 : ℝ)) (by norm_num) 5)
    norm_num [sum_range_succ, Nat.factorial]
  have g : log 2 < 25 / 36 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    exact b
  have a :
      ((9 + l : ℕ) : ℝ) * log 2 ≤
        ((35 + 2 * (l : ℝ)) / 14) ^ 2 := by
    push_cast
    have f := iC (le_of_lt g)
      (show (0 : ℝ) ≤ ((9 + l : ℕ) : ℝ) by positivity)
    push_cast at f
    nlinarith [iO (l : ℝ)]
  have d := sqrt_le_sqrt a
  have c : 0 ≤ (35 + 2 * (l : ℝ)) / 14 := by positivity
  rw [sqrt_sq c] at d
  unfold fD
  nlinarith
lemma cY {n : ℕ} (q : 0 < n) (θ : ℝ)
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∃ g : Fin (fB n),
      |θ - fA n g| ≤ π / (64 * n) := by
  have s : (0 : ℝ) < n := by exact_mod_cast q
  have l : (0 : ℝ) < π := j1
  have d : 0 < fB n := by
    simp [fB, q]
  by_cases hend : θ = π / 2
  · let g : Fin (fB n) :=
      ⟨fB n - 1, Nat.sub_lt d (by omega)⟩
    refine ⟨g, ?_⟩
    have r : (fB n - 1 : ℕ) + 1 = fB n := by
      omega
    have a :
        θ - fA n g = π / (64 * n) := by
      rw [hend]
      simp only [fA, g]
      rw [show 2 * (fB n - 1) + 1 =
          2 * fB n - 1 by omega]
      simp only [fB]
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * (16 * n))]
      field_simp
      ring
    rw [a, iF (by positivity)]
  · have hθ_lt : θ < π / 2 :=
      lt_of_le_of_ne hθ.2 hend
    let y : ℝ := θ * (32 * n) / π
    have b : 0 ≤ y := by
      exact iL (iK hθ.1 (by positivity)) l.le
    have h : y < (fB n : ℕ) := by
      rw [fB]
      apply (div_lt_iff₀ l).2
      have m := mul_lt_mul_of_pos_right hθ_lt
        (show (0 : ℝ) < 32 * n by positivity)
      push_cast at m ⊢
      nlinarith
    let k : ℕ := ⌊y⌋₊
    have f : (k : ℝ) ≤ y := Nat.floor_le b
    have p : y < (k : ℝ) + 1 := by
      simpa [k] using Nat.lt_floor_add_one y
    have c : k < fB n := by
      exact_mod_cast iH f h
    let g : Fin (fB n) := ⟨k, c⟩
    refine ⟨g, ?_⟩
    have j : |y - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have a :
        θ - fA n g =
          (y - ((k : ℝ) + 1 / 2)) * (π / (32 * n)) := by
      simp only [fA, g]
      dsimp only [y]
      push_cast
      field_simp
      ring
    rw [a, iT, iF (by positivity :
      0 ≤ π / (32 * (n : ℝ)))]
    calc
      |y - ((k : ℝ) + 1 / 2)| * (π / (32 * n)) ≤
          (1 / 2) * (π / (32 * n)) :=
        iD j (by positivity)
      _ = π / (64 * n) := by ring
def d4 {n : ℕ} (c : 0 < n) :
    aR n (Fin (fB n)) where
  point := fA n
  ic := fun q ↦ fD q.2
  ig := fun q ↦ fF q.2
  h9 := by
    rw [Fintype.sum_prod_type]
    simp only
    calc
      (∑ _g : Fin (fB n),
          ∑ l : Fin n, exp (-(fD l) ^ 2 / 196)) =
          (fB n : ℝ) *
            ∑ l : Fin n, exp (-(fD l) ^ 2 / 196) := by
        simp only [Finset.sum_const, Finset.card_univ, card_fin,
          nsmul_eq_mul]
      _ ≤ (fB n : ℝ) * (1 / 256 : ℝ) := by
        apply iC (gw n)
        positivity
      _ = (n : ℝ) / 16 := by
        simp [fB]
        ring
  ie := fun _g l ↦ fE l
  cover := by
    intro a θ
    obtain ⟨θ', hθ', habs⟩ :=
      cQ n a θ
    obtain ⟨g, b⟩ := cY c θ' hθ'
    exact ⟨g, θ', b, habs⟩
lemma cZ {n : ℕ} (a : 0 < n) :
    Nonempty (aR n (Fin (16 * n))) :=
  ⟨d4 a⟩
end

end ai

end

section
namespace a6
open Filter Set MeasureTheory ProbabilityTheory Real a5 a9 aj
open scoped Topology ENNReal NNReal

abbrev gN {I : Type*} [Fintype I] (v : I → ℝ) : aT I := WithLp.toLp 2 v
def nC {I : Type*} [Fintype I] (v : I → ℝ) : aT I := (e4 v)⁻¹ • gN v
def sD {I : Type*} [Fintype I] (v x₀ : I → ℝ) (x : aT I) : ℝ := inner ℝ (nC v) (x - gN x₀)
def b4 {I : Type*} [Fintype I] [DecidableEq I] (δ : ℝ) (x : aT I) : Finset I := Finset.univ.filter fun i ↦ 1 - δ ≤ |x i|
def b5 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) (x : aT I) : Finset J :=
  Finset.univ.filter fun j ↦ 0 < e4 (v j) ∧ c j - δ ≤ |sD (v j) x₀ x|
def ce {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) (x : aT I) :=
  gL (fun j ↦ nC (v j)) (b4 δ x) (b5 δ v x₀ c x)
def fV (s γ : ℝ) (t : ℕ) (a y : ℝ) : ℝ := exp (-a ^ 2 / 16) * exp (s * (a / 5) * y - (a / 5) ^ 2 * γ ^ 2 * t / 2)
def cd {I J : Type*} [Fintype I] [Fintype J] (γ : ℝ) (t : ℕ) (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) (x : aT I) : ℝ :=
  ‖x‖ ^ 2 - 5 * ∑ j, (fV 1 γ t (c j) (sD (v j) x₀ x) + fV (-1) γ t (c j) (sD (v j) x₀ x))

lemma eK {I : Type*} [Fintype I] (v : I → ℝ) : ‖nC v‖ ≤ 1 := by
  by_cases hv : e4 v = 0
  · simp [nC, hv]
  · have a : e4 v = ‖gN v‖ := by rw [e4, EuclideanSpace.norm_eq]; simp only [iZ, sq_abs]
    rw [nC, norm_smul, iZ, abs_inv, a, iF (iQ _), inv_mul_cancel₀ (by rwa [← a])]
lemma fx {I : Type*} [Fintype I] (K : Submodule ℝ (aT I)) :
    (∀ w q, Integrable (fun ω : I → ℝ ↦ exp (q * inner ℝ w (K.starProjection (gN ω)))) (fy I) ∧
            ∫ ω, exp (q * inner ℝ w (K.starProjection (gN ω))) ∂fy I ≤ exp (q ^ 2 * ‖w‖ ^ 2 / 2)) ∧
    (∀ w, Integrable (fun ω : I → ℝ ↦ inner ℝ w (K.starProjection (gN ω))) (fy I) ∧
          ∫ ω, inner ℝ w (K.starProjection (gN ω)) ∂fy I = 0) ∧
    (Integrable (fun ω : I → ℝ ↦ ‖K.starProjection (gN ω)‖ ^ 2) (fy I) ∧
     ∫ ω, ‖K.starProjection (gN ω)‖ ^ 2 ∂fy I = (Module.finrank ℝ K : ℝ)) := by
  have h : MemLp id 2 fz := memLp_of_bounded b8 measurable_id.aestronglyMeasurable 2
  have c (a : I → ℝ) (i : I) : MemLp (fun ω : I → ℝ ↦ a i * ω i) 2 (fy I) :=
    (h.comp_measurePreserving (measurePreserving_eval (μ := fun _ : I ↦ fz) i)).const_mul (a i)
  have d (a : I → ℝ) : MemLp (fun ω : I → ℝ ↦ ∑ i, a i * ω i) 2 (fy I) := by
    simpa only [Finset.sum_apply] using memLp_finsetSum univ (fun i _ ↦ c a i)
  have j (a : I → ℝ) : ∫ ω, (∑ i, a i * ω i) ∂fy I = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (c a i).integrable (by norm_num)]
    exact sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, ← integral_map (μ := fy I) (f := fun x : ℝ ↦ x)
        (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable]
      unfold fy
      rw [show (fun f : I → ℝ ↦ f i) = Function.eval i from rfl,
        (measurePreserving_eval (μ := fun _ : I ↦ fz) i).map_eq, dP, mul_zero]
  have l (a : I → ℝ) : ∫ ω, (∑ i, a i * ω i) ^ 2 ∂fy I = ∑ i, a i ^ 2 := by
    have s : Var[fun ω : I → ℝ ↦ ∑ i, a i * ω i; fy I] = ∑ i, a i ^ 2 := by
      rw [show (fun ω : I → ℝ ↦ ∑ i, a i * ω i) = ∑ i, fun ω : I → ℝ ↦ a i * id (ω i) by funext ω; simp]
      unfold fy
      rw [variance_sum_pi fun i ↦ h.const_mul (a i)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [variance_const_mul]
      have t : Var[id; fz] = 1 := by
        rw [variance_eq_sub h]; simp only [Pi.pow_apply, id_eq, dP]
        have u : (fun x : ℝ ↦ x ^ 2) =ᵐ[fz] fun _ ↦ 1 := by
          filter_upwards [b6] with x hx; rw [← sq_abs, hx]; norm_num
        rw [integral_congr_ae u]; simp
      change a i ^ 2 * Var[id; fz] = a i ^ 2; rw [t, mul_one]
    rw [← s]; symm
    exact variance_of_integral_eq_zero (X := fun ω : I → ℝ ↦ ∑ i, a i * ω i)
      (Finset.measurable_fun_sum univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)).aemeasurable (j a)
  have m (w : aT I) (ω : I → ℝ) : inner ℝ w (K.starProjection (gN ω)) = ∑ i, K.starProjection w i * ω i := by
    rw [real_inner_comm, K.inner_starProjection_left_eq_right, real_inner_comm]
    simp [PiLp.inner_apply, gN, mul_comm]
  have g (ω : I → ℝ) : ‖K.starProjection (gN ω)‖ ^ 2 =
      ∑ k : Fin (Module.finrank ℝ K), inner ℝ ((stdOrthonormalBasis ℝ K k : K) : aT I) (gN ω) ^ 2 := by
    let b := stdOrthonormalBasis ℝ K
    let y : K := ⟨K.starProjection (gN ω), K.starProjection_apply_mem (gN ω)⟩
    change ‖y‖ ^ 2 = _; rw [← real_inner_self_eq_norm_sq y, ← b.sum_inner_mul_inner y y]
    refine sum_congr rfl fun k _ ↦ ?_
    have hp : inner ℝ (b k) y = inner ℝ ((b k : K) : aT I) (gN ω) :=
      K.inner_orthogonalProjectionOnto_eq_of_mem_left (b k) (gN ω)
    rw [real_inner_comm (b k) y, hp]; ring
  have n (k : Fin (Module.finrank ℝ K)) (ω : I → ℝ) :
      inner ℝ ((stdOrthonormalBasis ℝ K k : K) : aT I) (gN ω) =
        ∑ i, ((stdOrthonormalBasis ℝ K k : K) : aT I) i * ω i := by
    simp [PiLp.inner_apply, gN, mul_comm]
  refine ⟨fun w q ↦ ?_, fun w ↦ ?_, ?_, ?_⟩
  · simp_rw [m w]
    have p := dH I (fun i ↦ K.starProjection w i)
    refine ⟨p.integrable_exp_mul q, (p.mgf_le q).trans (exp_le_exp.mpr ?_)⟩
    have r : ((∑ i, (⟨(K.starProjection w i) ^ 2, iO _⟩ : ℝ≥0) : ℝ≥0) : ℝ) = ‖K.starProjection w‖ ^ 2 := by
      trans ∑ i, ((⟨(K.starProjection w i) ^ 2, iO _⟩ : ℝ≥0) : ℝ)
      · exact NNReal.coe_sum _ _
      · simp [EuclideanSpace.norm_sq_eq]
    rw [r]
    have z : ‖K.starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      nlinarith [iQ (K.starProjection w), iQ w, K.norm_starProjection_apply_le w]
    nlinarith [iO q]
  · simp_rw [m w]; exact ⟨(d _).integrable (by norm_num), j _⟩
  · simp_rw [g, n]; exact integrable_finsetSum univ fun k _ ↦ (d _).integrable_sq
  · simp_rw [g, n]
    rw [integral_finsetSum _ fun k _ ↦ (d _).integrable_sq]
    have v (k : Fin (Module.finrank ℝ K)) :
        ∫ ω, (∑ i, ((stdOrthonormalBasis ℝ K k : K) : aT I) i * ω i) ^ 2 ∂fy I = 1 := by
      rw [l, ← EuclideanSpace.real_norm_sq_eq]
      change ‖stdOrthonormalBasis ℝ K k‖ ^ 2 = 1; rw [OrthonormalBasis.norm_eq_one]; norm_num
    simp [v]
lemma d1 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (γ δ : ℝ) (t : ℕ) (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) (x : aT I) :
    ∃ ω : I → ℝ, (∀ i, |ω i| = 1) ∧
      cd γ t v x₀ c x + γ ^ 2 * Module.finrank ℝ (ce δ v x₀ c x) ≤
        cd γ (t + 1) v x₀ c (x + γ • (ce δ v x₀ c x).starProjection (gN ω)) := by
  let S := ce δ v x₀ c x
  have f := fx S
  have g (j : J) (ω : I → ℝ) : sD (v j) x₀ (x + γ • S.starProjection (gN ω)) =
      sD (v j) x₀ x + γ * inner ℝ (nC (v j)) (S.starProjection (gN ω)) := by
    rw [sD, sD, show x + γ • S.starProjection (gN ω) - gN x₀ = (x - gN x₀) + γ • S.starProjection (gN ω) by abel,
      inner_add_right, inner_smul_right]
  have d (s : ℝ) (hs : s ^ 2 = 1) (j : J) :
      Integrable (fun ω ↦ fV s γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω)))) (fy I) ∧
      ∫ ω, fV s γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω))) ∂fy I ≤
        fV s γ t (c j) (sD (v j) x₀ x) := by
    let a := c j / 5; let y := sD (v j) x₀ x; let q := s * a * γ
    let B := exp (-(c j) ^ 2 / 16) * exp (s * a * y - a ^ 2 * γ ^ 2 * t / 2 - a ^ 2 * γ ^ 2 / 2)
    have w : (fun ω ↦ fV s γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω)))) =
        fun ω ↦ B * exp (q * inner ℝ (nC (v j)) (S.starProjection (gN ω))) := by
      funext ω; rw [g]; dsimp only [fV, B, a, y, q]; rw [← exp_add, ← exp_add, ← exp_add]
      congr 1; push_cast; ring
    rw [w]
    refine ⟨(f.1 (nC (v j)) q).1.const_mul B, ?_⟩
    rw [integral_const_mul]
    have hB : 0 ≤ B := by positivity
    refine (iC (f.1 (nC (v j)) q).2 hB).trans ?_
    have q0 : ‖nC (v j)‖ ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self (iQ (nC (v j))) (eK (v j))]
    have n : q ^ 2 * ‖nC (v j)‖ ^ 2 / 2 ≤ q ^ 2 / 2 := by nlinarith [iO q]
    refine (iC (exp_le_exp.mpr n) hB).trans_eq ?_
    dsimp only [B, q, a, fV]; rw [mul_assoc, ← exp_add]; congr 1; exact congrArg exp (by nlinarith)
  have b (ω : I → ℝ) : ‖x + γ • S.starProjection (gN ω)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * γ * inner ℝ x (S.starProjection (gN ω)) + γ ^ 2 * ‖S.starProjection (gN ω)‖ ^ 2 := by
    rw [norm_add_sq_real]; simp only [norm_smul, iZ, inner_smul_right]; rw [mul_pow, sq_abs]; ring
  have r : Integrable (fun ω ↦ ‖x‖ ^ 2 + 2 * γ * inner ℝ x (S.starProjection (gN ω))) (fy I) :=
    (integrable_const _).add ((f.2.1 x).1.const_mul (2 * γ))
  have p : Integrable (fun ω ↦ ‖x + γ • S.starProjection (gN ω)‖ ^ 2) (fy I) := by
    simp_rw [b]; exact r.add (f.2.2.1.const_mul (γ ^ 2))
  have h (j : J) : Integrable (fun ω ↦ fV 1 γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω))) +
      fV (-1) γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω)))) (fy I) :=
    (d 1 (by norm_num) j).1.add (d (-1) (by norm_num) j).1
  have m : Integrable (fun ω ↦ ∑ j, (fV 1 γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω))) +
      fV (-1) γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω))))) (fy I) :=
    integrable_finsetSum univ fun j _ ↦ h j
  have l : ∫ ω, ‖x + γ • S.starProjection (gN ω)‖ ^ 2 ∂fy I = ‖x‖ ^ 2 + γ ^ 2 * Module.finrank ℝ S := by
    simp_rw [b]
    rw [integral_add r (f.2.2.1.const_mul (γ ^ 2)),
      integral_add (integrable_const _) ((f.2.1 x).1.const_mul (2 * γ)), integral_const, integral_const_mul,
      (f.2.1 x).2, mul_zero, add_zero, integral_const_mul, f.2.2.2, Measure.real,
      IsProbabilityMeasure.measure_univ, ENNReal.toReal_one, one_smul]
  have z : ∫ ω, (∑ j, (fV 1 γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω))) +
      fV (-1) γ (t + 1) (c j) (sD (v j) x₀ (x + γ • S.starProjection (gN ω))))) ∂fy I ≤
      ∑ j, (fV 1 γ t (c j) (sD (v j) x₀ x) + fV (-1) γ t (c j) (sD (v j) x₀ x)) := by
    rw [integral_finsetSum _ fun j _ ↦ h j]
    exact sum_le_sum fun j _ ↦ by
      rw [integral_add (d 1 (by norm_num) j).1 (d (-1) (by norm_num) j).1]
      exact add_le_add (d 1 (by norm_num) j).2 (d (-1) (by norm_num) j).2
  have u : cd γ t v x₀ c x + γ ^ 2 * Module.finrank ℝ S ≤
      ∫ ω, cd γ (t + 1) v x₀ c (x + γ • S.starProjection (gN ω)) ∂fy I := by
    dsimp only [cd]; rw [integral_sub p (m.const_mul 5), integral_const_mul, l]; linarith
  have k : fy I {ω | ¬ ∀ i, |ω i| = 1} = 0 := by
    rw [← ae_iff]; simpa only [Set.mem_ofPred_eq, not_not] using b7 I
  obtain ⟨ω, hωN, hω⟩ := exists_notMem_null_integral_le (μ := fy I) (p.sub (m.const_mul 5)) k
  exact ⟨ω, by simpa only [Set.mem_ofPred_eq, not_not] using hωN, u.trans hω⟩
universe u v

lemma fm (I : Type u) (J : Type v) [Fintype I] [Fintype J] [DecidableEq I] :
    aP I J := by
  classical
  intro v x₀ c hx₀ hc hentropy
  have q0 (ε : ℝ) (hε : 0 < ε) : ∃ x : I → ℝ, aE x ∧
      Fintype.card I ≤ 2 * (Finset.univ.filter fun i ↦ 1 - ε ≤ |x i|).card ∧
      ∀ j, |cb (x - x₀) (v j)| ≤ c j * e4 (v j) := by
    obtain ⟨q, hq⟩ := exists_nat_gt (max 1 (max (4 * sqrt (Fintype.card I)) (sqrt (Fintype.card I) / ε)))
    have z8 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq
    have qb : (0 : ℝ) < q := by linarith
    have z0 : 4 * sqrt (Fintype.card I) < q := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hq
    have hqε : sqrt (Fintype.card I) / ε < q := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hq
    let γ : ℝ := 1 / (q : ℝ); let δ : ℝ := γ * sqrt (Fintype.card I); let T : ℕ := 5 * q ^ 2
    have hγ0 : 0 ≤ γ := by positivity
    have hδSmall : δ ≤ 1 / 4 := by dsimp [δ, γ]; rw [one_div_mul_eq_div, iN qb]; linarith
    have hδEps : δ ≤ ε := by dsimp [δ, γ]; rw [one_div_mul_eq_div, iN qb]; have := (div_lt_iff₀ hε).mp hqε; linarith
    have q2 : γ ^ 2 * (T : ℝ) = 5 := by dsimp [γ, T]; push_cast; field_simp [qb.ne']
    let step (t : ℕ) (x : aT I) : aT I :=
      x + γ • (ce δ v x₀ c x).starProjection (gN (choose (d1 γ δ t v x₀ c x)))
    let W : ℕ → aT I := Nat.rec (gN x₀) step
    have m (t : ℕ) :
        (∀ i, |choose (d1 γ δ t v x₀ c (W t)) i| = 1) ∧
        cd γ t v x₀ c (W t) + γ ^ 2 * Module.finrank ℝ (ce δ v x₀ c (W t)) ≤ cd γ (t + 1) v x₀ c (W (t + 1)) :=
      choose_spec (d1 γ δ t v x₀ c (W t))
    have l (t : ℕ) : aE (W t) ∧ ∀ j, |sD (v j) x₀ (W t)| ≤ c j := by
      induction t with
      | zero => exact ⟨hx₀, fun j ↦ by simpa [W, sD] using hc j⟩
      | succ t ih =>
        let x := W t; let ω := choose (d1 γ δ t v x₀ c x); let d := (ce δ v x₀ c x).starProjection (gN ω)
        have hω := (m t).1
        have qg : ‖d‖ ≤ sqrt (Fintype.card I) := by
          have qq : ‖gN ω‖ ^ 2 = Fintype.card I := by
            rw [EuclideanSpace.norm_sq_eq]
            exact (sum_congr rfl fun i _ ↦ by rw [iZ, show (gN ω) i = ω i from rfl, hω, one_pow]).trans (by simp)
          exact ((ce δ v x₀ c x).norm_starProjection_apply_le _).trans (by rw [← sqrt_sq (iQ _), qq])
        have b := (eo (fun j ↦ nC (v j)) (b4 δ x) (b5 δ v x₀ c x) d).1
          ((ce δ v x₀ c x).starProjection_apply_mem _)
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · change |x i + γ * d i| ≤ 1
          by_cases hi : i ∈ b4 δ x
          · rw [b.1 i hi, mul_zero, add_zero]; exact ih.1 i
          · have z2 : |x i| + δ < 1 := by simpa [b4] using hi
            have q9 : |d i| ≤ ‖d‖ := by
              have h1 : d i ^ 2 ≤ ‖d‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; simp only [iZ, sq_abs]
                exact Finset.single_le_sum (fun k _ ↦ iO (d k)) (Finset.mem_univ i)
              nlinarith [sq_abs (d i), iP (d i), iQ d]
            have q1 := iR (x i) (γ * d i); rw [iT, iF hγ0] at q1
            have := iC (q9.trans qg) hγ0; linarith
        · by_cases hv : e4 (v j) = 0
          · simpa [sD, nC, hv] using ih.2 j
          · have qc : sD (v j) x₀ (W (t + 1)) = sD (v j) x₀ x + γ * inner ℝ (nC (v j)) d := by
              change inner ℝ (nC (v j)) (x + γ • d - gN x₀) = _
              rw [show x + γ • d - gN x₀ = (x - gN x₀) + γ • d by abel, inner_add_right, inner_smul_right, sD]
            rw [qc]
            by_cases w : j ∈ b5 δ v x₀ c x
            · rw [b.2 j w, mul_zero, add_zero]; exact ih.2 j
            · have f : 0 < e4 (v j) := lt_of_le_of_ne (iI _) (Ne.symm hv)
              have hy : |sD (v j) x₀ x| + δ < c j := by simpa [b5, f] using w
              have q9 : |inner ℝ (nC (v j)) d| ≤ sqrt (Fintype.card I) :=
                (abs_real_inner_le_norm _ _).trans ((mul_le_mul (eK (v j)) qg (iQ _) zero_le_one).trans_eq (one_mul _))
              have q1 := iR (sD (v j) x₀ x) (γ * inner ℝ (nC (v j)) d); rw [iT, iF hγ0] at q1
              have := iC q9 hγ0; linarith
    have z {s t : ℕ} (qr : s ≤ t) : b4 δ (W s) ⊆ b4 δ (W t) ∧ b5 δ v x₀ c (W s) ⊆ b5 δ v x₀ c (W t) := by
      induction t, qr using Nat.le_induction with
      | base => exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      | succ t _ ih =>
        let x := W t; let d := (ce δ v x₀ c x).starProjection (gN (choose (d1 γ δ t v x₀ c x)))
        have b := (eo (fun j ↦ nC (v j)) (b4 δ x) (b5 δ v x₀ c x) d).1
          ((ce δ v x₀ c x).starProjection_apply_mem _)
        refine ⟨ih.1.trans fun i hi ↦ ?_, ih.2.trans fun j w ↦ ?_⟩
        · have hi' : 1 - δ ≤ |x i| := (j7.mp hi).2
          exact j7.mpr ⟨Finset.mem_univ _, by change 1 - δ ≤ |x i + γ * d i|; rw [b.1 i hi, mul_zero, add_zero]; exact hi'⟩
        · have w' := (j7.mp w).2
          have qc : sD (v j) x₀ (W (t + 1)) = sD (v j) x₀ x := by
            change inner ℝ (nC (v j)) (x + γ • d - gN x₀) = sD (v j) x₀ x
            rw [show x + γ • d - gN x₀ = (x - gN x₀) + γ • d by abel, inner_add_right, inner_smul_right, b.2 j w, mul_zero, add_zero, sD]
          exact j7.mpr ⟨Finset.mem_univ _, w'.1, by rw [qc]; exact w'.2⟩
    have q3 (t : ℕ) : cd γ 0 v x₀ c (gN x₀) +
        γ ^ 2 * ∑ s ∈ range t, (Module.finrank ℝ (ce δ v x₀ c (W s)) : ℝ) ≤ cd γ t v x₀ c (W t) := by
      induction t with
      | zero => simp [W]
      | succ t ih => rw [sum_range_succ]; linarith [m t]
    have qe : Fintype.card I ≤ 2 * (b4 δ (W T)).card := by
      let C := (b4 δ (W T)).card; let D := (b5 δ v x₀ c (W T)).card; let N : ℝ := Fintype.card I
      by_contra hlt; have qh : 2 * C < Fintype.card I := Nat.lt_of_not_ge hlt
      have q8 : (T : ℝ) * (N - C - D) ≤ ∑ s ∈ range T, (Module.finrank ℝ (ce δ v x₀ c (W s)) : ℝ) := by
        rw [show (T : ℝ) * (N - C - D) = ∑ _s ∈ range T, (N - C - D) by simp; ring]
        refine sum_le_sum fun s hs ↦ ?_
        have qk : s ≤ T := (Finset.mem_range.mp hs).le
        have h1 : ((b4 δ (W s)).card : ℝ) ≤ C := by exact_mod_cast Finset.card_le_card (z qk).1
        have h2 : ((b5 δ v x₀ c (W s)).card : ℝ) ≤ D := by exact_mod_cast Finset.card_le_card (z qk).2
        have h3 : N ≤ (Module.finrank ℝ (ce δ v x₀ c (W s)) : ℝ) + (b4 δ (W s)).card + (b5 δ v x₀ c (W s)).card := by
          have := bA (fun j ↦ nC (v j)) (b4 δ (W s)) (b5 δ v x₀ c (W s))
          dsimp only [N, ce]
          exact_mod_cast (show Fintype.card I ≤ Module.finrank ℝ (gL (fun j ↦ nC (v j)) (b4 δ (W s)) (b5 δ v x₀ c (W s))) + (b4 δ (W s)).card + (b5 δ v x₀ c (W s)).card by omega)
        linarith
      have qf : cd γ 0 v x₀ c (gN x₀) + 5 * (N - C - D) ≤ cd γ T v x₀ c (W T) := by
        have := iC q8 (iO γ)
        rw [show 5 * (N - C - D) = γ ^ 2 * ((T : ℝ) * (N - C - D)) by rw [← q2]; ring]; linarith [q3 T]
      have hD : (D : ℝ) ≤ ∑ j, (fV 1 γ T (c j) (sD (v j) x₀ (W T)) + fV (-1) γ T (c j) (sD (v j) x₀ (W T))) := by
        calc (D : ℝ) = ∑ _j ∈ b5 δ v x₀ c (W T), (1 : ℝ) := by simp [D]
          _ ≤ ∑ j ∈ b5 δ v x₀ c (W T), (fV 1 γ T (c j) (sD (v j) x₀ (W T)) + fV (-1) γ T (c j) (sD (v j) x₀ (W T))) :=
            sum_le_sum fun j w ↦ by
              let a := c j; let y := sD (v j) x₀ (W T); let Q : ℝ := (a / 5) ^ 2 * γ ^ 2 * T / 2
              have ha : 0 ≤ a := hc j; have q6 : a - δ ≤ |y| := (j7.mp w).2.2
              have hQ : Q ≤ a ^ 2 / 10 := by
                have := iC q2.le (iL (iO (a / 5)) (by norm_num : (0 : ℝ) ≤ 2)); dsimp [Q]; nlinarith
              by_cases hlg : 16 * δ ≤ 3 * a
              · have z7 : 16 * a * δ ≤ 3 * a ^ 2 := by nlinarith [iC hlg ha]
                have r : 0 ≤ -a ^ 2 / 16 + a / 5 * |y| - Q := by nlinarith [iC q6 ha]
                rcases le_total 0 y with hy | hy
                · have h1 : 1 ≤ fV 1 γ T a y := by
                    rw [fV, ← exp_add]; exact one_le_exp (by rw [iF hy] at r; dsimp [Q] at r; linarith)
                  linarith [show 0 ≤ fV (-1) γ T a y by dsimp [fV]; positivity]
                · have h1 : 1 ≤ fV (-1) γ T a y := by
                    rw [fV, ← exp_add]; exact one_le_exp (by rw [abs_of_nonpos hy] at r; dsimp [Q] at r; linarith)
                  linarith [show 0 ≤ fV 1 γ T a y by dsimp [fV]; positivity]
              · have qz : a < 4 / 3 := by linarith [iV hlg]
                have qu : -1 / 2 ≤ -a ^ 2 / 16 - Q := by nlinarith [iO (a - 4 / 3)]
                have z3 := add_one_le_exp (-a ^ 2 / 16 - Q + a / 5 * y)
                have z6 := add_one_le_exp (-a ^ 2 / 16 - Q - a / 5 * y)
                have qv : exp (-a ^ 2 / 16 - Q + a / 5 * y) = fV 1 γ T a y := by rw [fV, ← exp_add]; congr 1; dsimp [Q]; ring
                have qx : exp (-a ^ 2 / 16 - Q - a / 5 * y) = fV (-1) γ T a y := by rw [fV, ← exp_add]; congr 1; dsimp [Q]; ring
                linarith
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ by dsimp [fV]; positivity
      have z5 : ∑ j, (fV 1 γ 0 (c j) (sD (v j) x₀ (gN x₀)) + fV (-1) γ 0 (c j) (sD (v j) x₀ (gN x₀))) ≤ N / 8 := by
        have h1 : (∑ j, (fV 1 γ 0 (c j) (sD (v j) x₀ (gN x₀)) + fV (-1) γ 0 (c j) (sD (v j) x₀ (gN x₀)))) =
            2 * ∑ j, exp (-(c j) ^ 2 / 16) := by simp [fV, sD, mul_sum, two_mul]
        rw [h1]; dsimp [N]; linarith
      have qy : ‖W T‖ ^ 2 ≤ N := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
          have := mul_self_le_mul_self (iP (W T i)) ((l T).1 i); simp only [iZ]; nlinarith [sq_abs (W T i)]).trans (by simp [N])
      have qt : 2 * (C : ℝ) < N := by dsimp [N]; exact_mod_cast qh
      dsimp only [cd] at qf; nlinarith [iO ‖gN x₀‖]
    refine ⟨fun i ↦ W T i, (l T).1, qe.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi ↦
      j7.mpr ⟨Finset.mem_univ _, by linarith [(j7.mp hi).2]⟩)), fun j ↦ ?_⟩
    by_cases hv : e4 (v j) = 0
    · rw [cc _ (v j) hv, hv]; simp
    · have f : 0 < e4 (v j) := lt_of_le_of_ne (iI _) (Ne.symm hv)
      have qs : sD (v j) x₀ (W T) * e4 (v j) = cb ((fun i ↦ W T i) - x₀) (v j) := by
        rw [sD, nC, inner_smul_left]; simp only [starRingEnd_apply, star_trivial]
        have h1 : (e4 (v j))⁻¹ * inner ℝ (gN (v j)) (W T - gN x₀) * e4 (v j) =
            inner ℝ (gN (v j)) (W T - gN x₀) := by field_simp [f.ne']
        rw [h1]; simp [cb, gN, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rw [← qs, iT, iF f.le]; exact iD ((l T).2 j) f.le
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  choose x hxC hxCard hxD using fun n ↦ q0 (ε n) (by dsimp [ε]; positivity)
  have qa : IsCompact {y : I → ℝ | aE y} := by
    rw [show {y : I → ℝ | aE y} = Set.pi Set.univ (fun _ : I ↦ Set.Icc (-1 : ℝ) 1) by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, mem_Icc, aE, abs_le]]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨xL, q4, h, qi, q7⟩ := qa.tendsto_subseq hxC
  have p (i : I) : Tendsto (fun n ↦ x (h n) i) atTop (nhds (xL i)) := tendsto_pi_nhds.mp q7 i
  refine ⟨xL, q4, ?_, fun j ↦ le_of_tendsto' (tendsto_finsetSum univ fun i _ ↦
      ((p i).sub tendsto_const_nhds).mul_const (v j i)).abs fun n ↦ hxD (h n) j⟩
  have hε0 : Tendsto ε atTop (nhds 0) := by
    simpa only [ε, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hεSub : Tendsto (fun n ↦ ε (h n)) atTop (nhds 0) := hε0.comp qi.tendsto_atTop
  have qo (i : I) : ∀ᶠ n in atTop, i ∈ Finset.univ.filter (fun i ↦ 1 - ε (h n) ≤ |x (h n) i|) → i ∈ di xL := by
    by_cases hf : i ∈ di xL
    · exact Eventually.of_forall fun _ _ ↦ hf
    · have qj : 0 < 1 - |xL i| := sub_pos.mpr (lt_of_le_of_ne (q4 i) (by simpa [di] using hf))
      have ht : Tendsto (fun n ↦ 1 - ε (h n) - |x (h n) i|) atTop (nhds (1 - |xL i|)) := by
        simpa using (tendsto_const_nhds.sub hεSub).sub (p i).abs
      filter_upwards [ht.eventually (isOpen_Ioi.mem_nhds qj)] with n hn b
      exact absurd (j7.mp b).2 (by linarith)
  have ql : ∀ᶠ n in atTop, Finset.univ.filter (fun i ↦ 1 - ε (h n) ≤ |x (h n) i|) ⊆ di xL :=
    (Filter.eventually_all.mpr qo).mono fun n hn j w ↦ hn j w
  obtain ⟨n, hn⟩ := ql.exists
  exact (hxCard (h n)).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hn))
end a6
end

section

lemma et (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

lemma cJ : av := by
  rw [av]
  have qb : ∀ᶠ n : ℕ in atTop, 1 ≤ (1 / 2 ^ 160 : ℝ) * sqrt n :=
    (Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) (j2 1)
  filter_upwards [a4.cK, j2 4096, qb]
    with n hpkg hn4096 habsorb
  classical
  obtain ⟨P⟩ := hpkg
  have r := P.ii; have q3 := r.iw; let F := P.i0
  have qa : 0 < n := r.i7
  have q : 2 * cH P.t + 2 ^ P.t ≤ n + 1 := q3.ir
  have hu : P.t + 12 ≤ n := (show P.t + 12 ≤ 2 ^ (P.t + 11) by simpa only [Nat.reduceAdd] using et (P.t + 11)).trans q3.iq
  have s : n + 1 ≤ 2 ^ n := et n
  obtain ⟨α, hα, htarget⟩ : ∃ α : ↥F.base → ℝ, a5.aL α ∧ ∀ j < n, |ai.dj F α j| ≤ 1 := by
    by_cases hb : F.base.card = 0
    · exact ai.cS F hb
    · exact ai.cR F (fun _ ↦ ai.dc n F.base.card)
        (ai.d8 qa F r.i4 (Nat.pos_of_ne_zero hb) P.h8)
        (fun I _ _ ↦ a6.fm I (Fin n))
  obtain ⟨ql⟩ := ai.cZ qa
  obtain ⟨c, qp, q8⟩ := ai.cX qa ql (ai.dj F α) htarget
    (fun I _ _ ↦ a6.fm I (_ × Fin n))
  obtain ⟨qs, qq⟩ := ai.gH qa F α (ad.e3 hn4096 F α hα)
  have qf : ∀ θ, ai.aI F θ → 10 * sqrt n ≤ |fb n c θ| := fun θ hd ↦ by
    have ht : |ai.gD F α θ| ≤ |fb n c θ| + |fb n c θ - ai.gD F α θ| := by
      simpa using abs_sub (fb n c θ) (fb n c θ - ai.gD F α θ)
    have h1 := qs θ hd; rw [ai.aM] at h1
    have h2 : |fb n c θ - ai.gD F α θ| ≤ 72 * sqrt n := q8 θ
    nlinarith [sqrt_pos.2 (show (0 : ℝ) < n by exact_mod_cast qa)]
  have qh : ∀ θ, |fb n c θ| ≤ 2 ^ 10 * sqrt n := fun θ ↦ by
    have ht : |fb n c θ| ≤ |ai.gD F α θ| + |fb n c θ - ai.gD F α θ| := by
      simpa [add_sub_cancel] using iR (ai.gD F α θ) (fb n c θ - ai.gD F α θ)
    have h1 := qq θ; rw [ai.aM] at h1
    have h2 : |fb n c θ - ai.gD F α θ| ≤ 72 * sqrt n := q8 θ
    norm_num at *; nlinarith [iI n]
  let cB := bY P.t; let eR := cF n P.t n
  let a (k : ℕ) : ℂ := if k % 2 = 0 then cB.coeff (k / 2) + eR.coeff (k / 2) else (c (k / 2) : ℂ)
  let b (k : ℕ) : ℂ := if k % 2 = 0 then cB.coeff (k / 2) - eR.coeff (k / 2) else -(c (k / 2) : ℂ)
  let cf : Fin (4 * n + 1) → ℂ := fun i ↦ if (i : ℕ) < 2 * n then b (2 * n - i) else if (i : ℕ) = 2 * n then 1 else a ((i : ℕ) - 2 * n)
  have d {j : ℕ} (hj : j ∈ cs P.t) : aL (cB.coeff j) := by
    rcases (eh P.t j).mp hj with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [show cB.coeff _ = (fJ P.t).coeff m from bC P.t m hm]
      exact bI hm
    · rw [show cB.coeff _ = (fM P.t).coeff m from bD P.t m hm]
      exact bM hm
  have g {j : ℕ} (hj : j ∉ cs P.t) : cB.coeff j = 0 :=
    Polynomial.notMem_support_iff.mp (by rwa [show cB.support = cs P.t from gC P.t])
  have q1 : cB.support ⊆ range (n + 1) := by
    rw [show cB.support = cs P.t from gC P.t]; exact ct q
  have q5 (k : ℕ) : (cB.coeff k).im = 0 := by
    by_cases hk : k ∈ cs P.t
    · rcases d hk with h | h <;> simp [h]
    · simp [g hk]
  have u : eR.support ⊆ range (n + 1) := fun k hk ↦ by
    rw [j5]; by_contra hge
    have qg : k ∉ cs P.t := fun h ↦ by have := Finset.mem_range.mp (ct q h); omega
    exact Polynomial.mem_support_iff.mp hk (by
      simp [eR, cF, coeff_sub, bH, show ¬k < n + 1 by omega, bE P.t k qg])
  have q6 (k : ℕ) : (eR.coeff k).im = 0 := by
    by_cases hk : k < n + 1
    · by_cases qg : k ∈ cs P.t
      · simp [eR, bF hu q qg]
      · have : eR.coeff k = (fJ n).coeff k := by
          simp [eR, cF, coeff_sub, bH, hk, bE P.t k qg]
        rw [this]; rcases bI (hk.trans_le s) with h | h <;> simp [h]
    · simp [Polynomial.notMem_support_iff.mp fun h ↦ hk (Finset.mem_range.mp (u h))]
  have v {k : ℕ} (ze : 1 ≤ k) (zd : k ≤ 2 * n) : aL (a k) ∧ aL (b k) := by
    dsimp [a, b]; split_ifs with hp
    · have z6 : 1 ≤ k / 2 := by omega
      have qw : k / 2 ≤ n := by omega
      by_cases hC : k / 2 ∈ cs P.t
      · rw [show eR.coeff (k / 2) = 0 from bF hu q hC, add_zero, sub_zero]
        exact ⟨d hC, d hC⟩
      · rw [g hC, zero_add, zero_sub]
        have hs := bG s ((ei n P.t (k / 2)).2 ⟨z6, qw, hC⟩)
        rcases hs with h | h <;> rw [h] <;> simp [aL]
    · rcases qp (k / 2) with h | h <;> rw [h] <;> simp [aL]
  refine ⟨⟨cf, fun i ↦ ?_, cx P.t, evenSine n P.t n, fb n c, ai.aI F, fun θ ↦ ?_,
    P.upper, aV q3 s, qh, fun θ hθ hs ↦ ?_, fun θ _ hd ↦ qf θ hd⟩⟩
  · dsimp [cf]; split_ifs with h1 h2
    · exact (v (by omega) (by omega)).2
    · left; rfl
    · exact (v (by omega) (by omega)).1
  · let z := gU θ; have hz : z ≠ 0 := gW θ
    let w := gU (2 * θ)
    have qt : w = z ^ 2 := by
      simp only [w, z, gU, ← exp_nat_mul]; congr 1; push_cast; ring
    have qm (x : ℝ) : starRingEnd ℂ (gU x) = (gU x)⁻¹ := by
      rw [gU, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
    have l (p : Polynomial ℂ) (hs : p.support ⊆ range (n + 1)) (z3 : ∀ k, (p.coeff k).im = 0) :
        p.eval w = ∑ j ∈ range (n + 1), p.coeff j * w ^ j ∧
        starRingEnd ℂ (p.eval w) = ∑ j ∈ range (n + 1), p.coeff j * w⁻¹ ^ j := by
      have h1 : p.eval w = ∑ j ∈ range (n + 1), p.coeff j * w ^ j := by
        rw [eval_eq_sum, sum_def, Finset.sum_subset hs fun k _ hk ↦ by simp [Polynomial.notMem_support_iff.mp hk]]
      refine ⟨h1, ?_⟩
      rw [h1, map_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Complex.conj_eq_iff_im.mpr (z3 j), map_pow, qm]
    have qe : (fh (4 * n) cf).eval z =
        z ^ (2 * n) * (1 + ∑ k ∈ Finset.Icc 1 (2 * n), (a k * z ^ k + b k * z⁻¹ ^ k)) := by
      rw [cp]
      let tm (j : ℕ) : ℂ := if h : j < 4 * n + 1 then cf ⟨j, h⟩ * z ^ j else 0
      have h0 : (∑ i : Fin (4 * n + 1), cf i * z ^ (i : ℕ)) = ∑ j ∈ range (4 * n + 1), tm j := by
        rw [← Fin.sum_univ_eq_sum_range tm]; exact sum_congr rfl fun i _ ↦ by simp only [tm, dif_pos i.isLt]
      rw [h0, show 4 * n + 1 = 2 * n + (1 + 2 * n) by omega, sum_range_add, sum_range_add (fun j ↦ tm (2 * n + j)) 1 (2 * n),
        Finset.sum_range_one, Nat.add_zero]
      have qv : ∑ j ∈ range (2 * n), tm j = z ^ (2 * n) * ∑ k ∈ Finset.Icc 1 (2 * n), b k * z⁻¹ ^ k := by
        rw [mul_sum]
        refine sum_bij (fun j _ ↦ 2 * n - j) (fun j hj ↦ Finset.mem_Icc.2 ⟨by rw [j5] at hj; omega, by omega⟩)
          (fun x hx y hy h ↦ by rw [j5] at hx hy; omega)
          (fun k hk ↦ ⟨2 * n - k, Finset.mem_range.2 (by rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩)
          (fun j hj ↦ ?_)
        rw [j5] at hj
        simp only [tm, dif_pos (by omega : j < 4 * n + 1), cf, if_pos hj]
        rw [inv_pow, ← mul_assoc, mul_comm (z ^ (2 * n)), mul_assoc, ← pow_sub₀ z hz (by omega : 2 * n - j ≤ 2 * n),
          show 2 * n - (2 * n - j) = j by omega]
      have qn : tm (2 * n) = z ^ (2 * n) := by
        simp only [tm, dif_pos (by omega : 2 * n < 4 * n + 1), cf, lt_irrefl, ↓reduceIte, one_mul]
      have qu : ∑ j ∈ range (2 * n), tm (2 * n + (1 + j)) = z ^ (2 * n) * ∑ k ∈ Finset.Icc 1 (2 * n), a k * z ^ k := by
        rw [mul_sum]
        refine sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Icc.2 ⟨by omega, by rw [j5] at hj; omega⟩)
          (fun x _ y _ h ↦ by omega) (fun k hk ↦ ⟨k - 1, Finset.mem_range.2 (by rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩)
          (fun j hj ↦ ?_)
        rw [j5] at hj
        simp only [tm, dif_pos (by omega : 2 * n + (1 + j) < 4 * n + 1), cf,
          if_neg (by omega : ¬2 * n + (1 + j) < 2 * n), if_neg (by omega : 2 * n + (1 + j) ≠ 2 * n)]
        rw [show 2 * n + (1 + j) - 2 * n = j + 1 by omega, show 2 * n + (1 + j) = 2 * n + (j + 1) by omega, pow_add]; ring
      rw [qv, qn, qu, sum_add_distrib]; ring
    have qr (f : ℕ → ℂ) : ∑ k ∈ Finset.Icc 1 (2 * n), f k =
        (∑ j ∈ Finset.Icc 1 n, f (2 * j)) + ∑ j ∈ range n, f (2 * j + 1) := by
      have z7 : (Finset.Icc 1 (2 * n)).filter (fun k ↦ k % 2 = 0) = (Finset.Icc 1 n).image (fun j ↦ 2 * j) := by
        ext k; simp only [mem_filter, Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨k / 2, ⟨by omega, by omega⟩, by omega⟩, fun ⟨j, ⟨h1, h2⟩, hj⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      have z5 : (Finset.Icc 1 (2 * n)).filter (fun k ↦ ¬k % 2 = 0) = (range n).image (fun j ↦ 2 * j + 1) := by
        ext k; simp only [mem_filter, Finset.mem_Icc, Finset.mem_image, j5]
        exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨k / 2, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * n)) (fun k ↦ k % 2 = 0) f, z7, z5,
        sum_image (fun _ _ _ _ h ↦ by omega), sum_image (fun _ _ _ _ h ↦ by omega)]
    rw [qe, qr]; congr 1
    have z0 : ∑ j ∈ Finset.Icc 1 n, (a (2 * j) * z ^ (2 * j) + b (2 * j) * z⁻¹ ^ (2 * j)) =
        ((2 * cx P.t θ : ℝ) : ℂ) + ((2 * evenSine n P.t n θ : ℝ) : ℂ) * Complex.I := by
      have qk : ∑ j ∈ Finset.Icc 1 n, (a (2 * j) * z ^ (2 * j) + b (2 * j) * z⁻¹ ^ (2 * j)) =
          (∑ j ∈ Finset.Icc 1 n, (cB.coeff j * w ^ j + cB.coeff j * w⁻¹ ^ j)) +
          (∑ j ∈ Finset.Icc 1 n, (eR.coeff j * w ^ j - eR.coeff j * w⁻¹ ^ j)) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
        have h1 : z ^ (2 * j) = w ^ j := by rw [qt, pow_mul]
        have h2 : z⁻¹ ^ (2 * j) = w⁻¹ ^ j := by rw [qt, inv_pow, pow_mul, inv_pow]
        simp only [a, b, Nat.mul_mod_right, ↓reduceIte, show 2 * j / 2 = j by omega, h1, h2]; ring
      have qj (f : ℕ → ℂ) (qz : f 0 = 0) : ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ range (n + 1), f j := by
        rw [Finset.sum_range_succ', qz, add_zero]
        exact sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ Finset.mem_range.2 (by rw [Finset.mem_Icc] at hj; omega))
          (fun x hx y hy h ↦ by rw [Finset.mem_Icc] at hx hy; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by rw [j5] at hj; omega⟩, by omega⟩)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega])
      have z4 : cB.coeff 0 = 0 := g fun h ↦ by
        rcases (eh P.t 0).mp h with ⟨j, _, h⟩ | ⟨j, _, h⟩ <;> have : 0 < cH P.t := j4 _ <;> omega
      rw [qk, qj _ (by simp [z4]), qj _ (by simp), sum_add_distrib, sum_sub_distrib,
        ← (l cB q1 q5).1, ← (l cB q1 q5).2,
        ← (l eR u q6).1, ← (l eR u q6).2,
        Complex.add_conj, Complex.sub_conj]
      rfl
    have z1 : ∑ j ∈ range n, (a (2 * j + 1) * z ^ (2 * j + 1) + b (2 * j + 1) * z⁻¹ ^ (2 * j + 1)) =
        ((2 * fb n c θ : ℝ) : ℂ) * Complex.I := by
      rw [fb]; push_cast; simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * j + 1) / 2 = j := by omega
      have hi : z⁻¹ ^ (2 * j + 1) = (cos ((2 * j + 1 : ℕ) * θ) : ℂ) - (sin ((2 * j + 1 : ℕ) * θ) : ℂ) * Complex.I := by
        dsimp [z]; rw [← gX, gY]; simp [cos_neg, sin_neg]; ring_nf
      simp only [a, b, if_neg h1, h2, f4]
      rw [show z ^ (2 * j + 1) = (cos ((2 * j + 1 : ℕ) * θ) : ℂ) + (sin ((2 * j + 1 : ℕ) * θ) : ℂ) * Complex.I from gY θ (2 * j + 1), hi]
      push_cast; ring
    rw [z0, z1, bl]; push_cast; ring
  · have hγL : (1 / 2 ^ 43 : ℝ) < P.γ := r.i2
    have hγ : 0 < P.γ := (by positivity : (0 : ℝ) < 1 / 2 ^ 43).trans hγL
    have za : (1 / 2 ^ 22 : ℝ) < sqrt P.γ := by
      have : (1 / 2 ^ 22 : ℝ) ^ 2 < P.γ := (by norm_num : (1 / 2 ^ 22 : ℝ) ^ 2 < 1 / 2 ^ 43).trans hγL
      nlinarith [iJ hγ.le, iI P.γ]
    have hδ : (1 / 2 ^ 160 : ℝ) < a4.c0 P.γ := by
      rw [a4.c0]
      have z2 : (1 / 2 ^ 43 : ℝ) ^ 3 < P.γ ^ 3 := by gcongr
      calc (1 / 2 ^ 160 : ℝ) < (1 / 2 ^ 8 : ℝ) * (1 / 2 ^ 43 : ℝ) ^ 3 * (1 / 2 ^ 22 : ℝ) := by norm_num
        _ < (1 / 2 ^ 8 : ℝ) * P.γ ^ 3 * sqrt P.γ := by gcongr
    nlinarith [P.lower θ hθ hs, iI n]
end

end a7

namespace OMA.a8
open Finset Filter Green84

def ap (n : ℕ) (l u : ℝ) : Prop :=
  ∃ ε : Fin (n + 1) → ℤ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → l * √n ≤ ‖signPoly ε z‖ ∧ ‖signPoly ε z‖ ≤ u * √n

lemma gZ {n : ℕ} {l u l' u' : ℝ} (h : ap n l u)
    (c : l' ≤ l) (d : u ≤ u') : ap n l' u' := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨a, b⟩ := h z hz
  exact ⟨(mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg _)).trans a,
    b.trans (mul_le_mul_of_nonneg_right d (Real.sqrt_nonneg _))⟩
def g9 (n : ℕ) (k : Fin (n + 1)) : ℤ := if k = 0 then -1 else 1

lemma ga (n : ℕ) (z : ℂ) :
    signPoly (g9 n) z = (∑ j ∈ range (n + 1), z ^ j) - 2 := by
  unfold signPoly
  rw [Fin.sum_univ_succ, Finset.sum_range_succ']
  simp [g9]
  rw [Fin.sum_univ_eq_sum_range (fun i => z ^ (i + 1))]
  ring

lemma gb {n : ℕ} (l : 2 ≤ n) {z : ℂ} (g : ‖z‖ = 1) :
    signPoly (g9 n) z ≠ 0 := by
  rw [ga]
  intro bad
  have c : ∑ j ∈ range (n+1), z ^ j = 2 := sub_eq_zero.mp bad
  have b := geom_sum_mul z (n+1)
  rw [c] at b
  have f : z ^ (n+1) = z + z - 1 := by linear_combination -b
  have d : ‖z + z - 1‖ = 1 := by rw [← f, norm_pow, g, one_pow]
  have a : Complex.normSq z = 1 := by rw [← Complex.sq_norm, g]; norm_num
  have a' : Complex.normSq (z+z-1) = 1 := by rw [← Complex.sq_norm, d]; norm_num
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, sub_zero] at a a'
  have h : z.re = 1 := by nlinarith
  have hi : z.im = 0 := by rw [h] at a; nlinarith
  have k : z = 1 := Complex.ext h hi
  subst z
  simp at c
  norm_cast at c
  omega
lemma fi {n : ℕ} (d : 2 ≤ n) :
    ∃ l u : ℝ, 0 < l ∧ ap n l u := by
  let f := fun z : ℂ => ‖signPoly (g9 n) z‖
  have p : Continuous f := by
    unfold f signPoly
    fun_prop
  let S := Metric.sphere (0 : ℂ) 1
  have m : S.Nonempty := ⟨1, mem_sphere_zero_iff_norm.mpr (norm_one)⟩
  obtain ⟨a, j, c⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn m p.continuousOn
  obtain ⟨b, r, g⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn m p.continuousOn
  have j' : 0 < f a := norm_pos_iff.mpr (gb d (mem_sphere_zero_iff_norm.mp j))
  have d' : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  refine ⟨f a / √n, f b / √n, div_pos j' d', g9 n, ?_, ?_⟩
  · intro k
    by_cases h : k = 0 <;> simp [g9, h]
  · intro z q
    rw [div_mul_cancel₀ _ d'.ne', div_mul_cancel₀ _ d'.ne']
    exact ⟨c (mem_sphere_zero_iff_norm.mpr q), g (mem_sphere_zero_iff_norm.mpr q)⟩
lemma d5 (k : ℕ) {l u : ℝ} (d : 0 < l)
    (h : ∀ n, k+2 ≤ n → ap n l u) :
    ∃ δ Δ : ℝ, 0 < δ ∧ ∀ n, 2 ≤ n → ap n δ Δ := by
  induction k generalizing l u with
  | zero => exact ⟨l, u, d, h⟩
  | succ k ih =>
    obtain ⟨a, b, g, c⟩ := fi (n := k+2) (by omega)
    apply ih (l := min l a) (u := max u b) (lt_min d g)
    intro n f
    rcases f.eq_or_lt with rfl | hlt
    · exact gZ c (min_le_right ..) (le_max_right ..)
    · exact gZ (h n (by omega)) (min_le_left ..) (le_max_left ..)
lemma dl {n : ℕ} {l u : ℝ} (p : Polynomial ℂ)
    (d : p.degree = n) (c : ∀ i ≤ n, p.coeff i = 1 ∨ p.coeff i = -1)
    (f : ∀ z : ℂ, ‖z‖ = 1 → l * √n ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ u * √n) :
    ap n l u := by
  classical
  let ε (k : Fin (n+1)) : ℤ := if p.coeff k = 1 then 1 else -1
  have a (k : Fin (n+1)) : (ε k : ℂ) = p.coeff k := by
    rcases c k (by omega) with hk | hk
    · simp [ε, hk]
    · simp [ε, hk, show (-1 : ℂ) ≠ 1 by norm_num]
  refine ⟨ε, fun k => by by_cases h : p.coeff k = 1 <;> simp [ε, h], fun z hz => ?_⟩
  have b : signPoly ε z = p.eval z := by
    unfold signPoly
    simp_rw [a]
    rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * z ^ k)]
    exact (Polynomial.eval_eq_sum_range' (by rw [Polynomial.natDegree_eq_of_degree_eq_some d]; omega) z).symm
  simpa only [b] using f z hz
end OMA.a8

open OMA.a8 Filter in
theorem OMA_Green84.bbmst : type_of% @Green84.green_84.variants.bbmst := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (a7.cM
    a7.cJ)
  obtain ⟨δ, Δ, hδ, h⟩ := d5 N (l := 1 / 2 ^ 163) (u := 2 ^ 13) (by positivity) (by
    intro n hn
    obtain ⟨p, hp, flat⟩ := hN n (by omega)
    exact dl p hp.1 hp.2 flat)
  exact ⟨δ, max (δ + 1) Δ, hδ, (lt_add_one δ).trans_le (le_max_left ..),
    fun n hn => gZ (h n hn) le_rfl (le_max_right ..)⟩

theorem OMA.solution : type_of% @Green84.green_84.variants.bbmst :=
  OMA_Green84.bbmst
