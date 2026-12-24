import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib


noncomputable section
open Set MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6

def quinticPhaseArea (α β f g : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0

theorem lintegral_Icc_translate (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ x in Icc a b, f (x+c)) = ∫⁻ x in Icc (a+c) (b+c), f x := by
  have hm (x : ℝ) : x+c ∈ Icc (a+c) (b+c) ↔ x ∈ Icc a b := by
    simp only [mem_Icc, add_le_add_iff_right]
  calc
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f (x+c) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply,hm]
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f x :=
      lintegral_add_right_eq_self (μ:=volume) _ c
    _ = _ := lintegral_indicator measurableSet_Icc _

theorem lintegral_Icc_double (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0  ≤  T) :
    (∫⁻ x in Icc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Icc (0:ℝ) T, f x) +
      ∫⁻ x in Icc (0:ℝ) T, f (x+T) := by
  have hs : (∫⁻ x in Ioc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Ioc (0:ℝ) T, f x) + ∫⁻ x in Ioc T (2*T), f x := by
    rw [← Ioc_union_Ioc_eq_Ioc hT (by linarith : T  ≤  2*T),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have ht := lintegral_Icc_translate f 0 T T
  rw [zero_add,show T+T=2*T by ring] at ht
  rw [ht]
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using hs

theorem lintegral_Ioi_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f (-h)) = ∫⁻ h in Iio (0:ℝ), f h := by
  calc
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f (-h) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro h
      simp only [Set.indicator_apply,mem_Ioi,mem_Iio,neg_lt_zero]
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f h :=
      lintegral_neg_eq_self (μ:=volume) _
    _ = _ := lintegral_indicator measurableSet_Iio _

theorem lintegral_Ioi_add_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f h) + (∫⁻ h in Ioi (0:ℝ), f (-h)) =
      ∫⁻ h : ℝ, f h := by
  rw [lintegral_Ioi_comp_neg,Measure.restrict_congr_set Iio_ae_eq_Iic]
  simpa only [compl_Ioi] using lintegral_add_compl f (A:=Ioi (0:ℝ)) measurableSet_Ioi

theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited

structure Column where
  slopeEnd : ℕ
  bands : List Band
  deriving Inhabited

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (p : Cubic) (t : ℤ) : ℤ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.deriv (p : Cubic) (t : ℤ) : ℤ := p.b+t*(2*p.c+3*p.d*t)

/-- The four Bernstein coefficients multiplied by three. The polynomial's
argument is the square of the height in grid units. -/
def Cubic.positive (p : Cubic) (w : Band) : Bool :=
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  let v := 3*p.eval l
  let u := 3*p.eval r
  decide (0<v ∧ 0<v+(r-l)*p.deriv l ∧ 0<u-(r-l)*p.deriv r ∧ 0<u)

structure Vertex where
  poly : Cubic
  slopeLo : ℤ

def scale : ℤ := 27*65536^4*60000

def vertex (samples : ℕ→ℤ) (i k : ℕ) : Vertex :=
  let y := QuinticSineGrid.span samples (5*k+2*i)
  let j := QuinticSineGrid.span samples (3*k+2*i)
  let z := QuinticSineGrid.span samples (2*k)
  let c := QuinticSineGrid.span samples (2*k+256)
  let j₂ := j.square
  let a₀ := 4*60000*(y.mul (j.mul j₂)).lo-12*27*65536^4
  let a₁ := 9*65536^2*60000*(3*z.square.lo-4*j₂.hi)-30*27*65536^4
  let a₂ := 4*27*65536^3*60000*c.lo-5*27*65536^4
  ⟨⟨a₀*512^6,a₁*512^4,a₂*512^2,-4*scale⟩,(y.mul j).lo⟩

def vertices (samples : ℕ→ℤ) (i k : ℕ) : List Vertex :=
  [vertex samples i k,vertex samples (i+1) k,vertex samples i (k+1),vertex samples (i+1) (k+1)]

def Vertex.slopeCheck (v : Vertex) (m : ℕ) : Bool :=
  decide (7500*65536^2*(m:ℤ)^2 < 512^2*(2500*v.slopeLo-65536^2))

def bandsCheck (vs : List Vertex) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    decide (prev ≤ w.lo ∧ w.lo<w.hi) && vs.all (fun v=>v.poly.positive w) && bandsCheck vs w.hi ws

def columnCheck (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := vertices samples i k
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeCheck c.slopeEnd)) && bandsCheck vs 0 c.bands

def blockCheck (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck samples i k c && blockCheck samples i (k+1) cs

def bandUnits (ws : List Band) := (ws.map (fun w=>w.hi-w.lo)).sum
def columnUnits (c : Column) := c.slopeEnd + bandUnits c.bands
def blockUnits (cs : List Column) := (cs.map columnUnits).sum

/-- Each leaf checks adjacent angular columns; joins concatenate contiguous
segments and add their independently certified amounts of area. -/
inductive Segment (samples : ℕ→ℤ) (i : ℕ) : ℕ→ℕ→ℕ→Prop where
  | checked (k n u : ℕ) (cs : List Column) (ok : blockCheck samples i k cs=true)
      (endpoint : k+cs.length=n) (width : blockUnits cs=u) : Segment samples i k n u
  | join {k m n u v : ℕ} : Segment samples i k m u → Segment samples i m n v →
      Segment samples i k n (u+v)

end EHP.Certificates.QuinticPaired

open Set
namespace EHP.Certificates

/-- Integer coefficients of the height polynomial. Its fifth coefficient
vanishes identically. -/
structure HeightSextic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  g : ℤ

namespace HeightSextic

def value {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.a + t*(p.b + t*(p.c + t*(p.d + t*(p.e + t^2*p.g))))

def first {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.b + t*(2*p.c + t*(3*p.d + t*(4*p.e + 6*t^2*p.g)))

def second {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  2*p.c + t*(6*p.d + t*(12*p.e + 30*t^2*p.g))

def third {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  6*p.d + t*(24*p.e + 120*t^2*p.g)

/-- The seven Bernstein coefficients on [l,u], multiplied by 120. The
last three are evaluated at the right endpoint. -/
structure Controls (R : Type*) where
  b₀ : R
  b₁ : R
  b₂ : R
  b₃ : R
  b₄ : R
  b₅ : R
  b₆ : R

def controls {R : Type*} [Ring R] (p : HeightSextic) (l u : R) : Controls R :=
  let w := u-l
  let L := 120*p.value l
  let U := 120*p.value u
  let dL := w*p.first l
  let dU := w*p.first u
  let sL := w^2*p.second l
  let sU := w^2*p.second u
  ⟨L, L+20*dL, L+40*dL+4*sL, L+60*dL+12*sL+w^3*p.third l,
    U-40*dU+4*sU, U-20*dU, U⟩

def Controls.Positive {R : Type*} [Zero R] [LT R] (B : Controls R) : Prop :=
  0<B.b₀ ∧ 0<B.b₁ ∧ 0<B.b₂ ∧ 0<B.b₃ ∧ 0<B.b₄ ∧ 0<B.b₅ ∧ 0<B.b₆

instance {R : Type*} [Zero R] [LT R] [DecidableLT R] (B : Controls R) : Decidable B.Positive :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def positive (p : HeightSextic) (w : QuinticPaired.Band) : Bool :=
  decide ((p.controls (w.lo:ℤ) w.hi).Positive)

set_option maxHeartbeats 6000000 in
private theorem expansion (p : HeightSextic) (l u x : ℝ) :
    let B := p.controls l u
    120*(u-l)^6*p.value x =
      B.b₀*(u-x)^6 + 6*B.b₁*(u-x)^5*(x-l) + 15*B.b₂*(u-x)^4*(x-l)^2 +
      20*B.b₃*(u-x)^3*(x-l)^3 + 15*B.b₄*(u-x)^2*(x-l)^4 +
      6*B.b₅*(u-x)*(x-l)^5 + B.b₆*(x-l)^6 := by
  dsimp only [controls,value,first,second,third]
  push_cast
  ring

theorem positive_sound {p : HeightSextic} {w : QuinticPaired.Band}
    (hw : w.lo<w.hi) (hc : p.positive w=true) {x : ℝ}
    (hx : x ∈ Icc (w.lo:ℝ) w.hi) : 0 < p.value x := by
  have hz : (p.controls (w.lo:ℤ) w.hi).Positive := of_decide_eq_true hc
  have hr : (p.controls (w.lo:ℝ) w.hi).Positive := by
    dsimp only [Controls.Positive,controls,value,first,second,third] at hz ⊢
    exact_mod_cast hz
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  have hL := sub_nonneg.mpr hx.1
  have hU := sub_nonneg.mpr hx.2
  have hwidth : (w.lo:ℝ)<w.hi := by exact_mod_cast hw
  have H := expansion p (w.lo:ℝ) w.hi x
  dsimp only at H
  have pos : 0 < 120*((w.hi:ℝ)-w.lo)^6*p.value x := by
    rw [H]
    rcases lt_or_ge x (w.hi:ℝ) with h|h
    · have hU' := sub_pos.mpr h
      positivity
    · have hL' := sub_pos.mpr (hwidth.trans_le h)
      positivity
  exact pos_of_mul_pos_right pos (by positivity)

end HeightSextic
end EHP.Certificates

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticQuarter

open QuinticPaired (Band bandUnits quarter)

/-- Integer enclosure for 65536 times the sine between consecutive grid
points in the first quadrant. -/
def cell (i : ℕ) : IntSpan :=
  ⟨max 0 (quarter (4*i)-2), min 65536 (quarter (4*(i+1))+2)⟩

/-- Each of the two alternatives for the maximum in the four-height test
is checked after multiplying the expression by 432 · 65536^6. -/
def score (r y x : IntSpan) (pos first : Bool) (w : Band) : ℤ :=
  let S : ℤ := 65536
  let l : ℤ := 128*(w.lo:ℤ)
  let u : ℤ := 128*(w.hi:ℤ)
  let a := u*r.hi*y.hi*S^3
  let b := u^4*S^2
  let odd := if pos then 1728*S*r.lo*x.lo*l^3 else -(1728*S*r.hi*x.hi*u^3)
  432*S^2*(r.lo*y.lo)^2 - y.hi*S^5 -
    108*(if first then 2*a+2*b else a+4*b) - 36*S^4*u^2 - 1728*u^6 + odd

def bandsCheck (r y x : IntSpan) (pos : Bool) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws => decide (prev  ≤  w.lo ∧ w.lo < w.hi ∧
      0 < score r y x pos true w ∧ 0 < score r y x pos false w) &&
      bandsCheck r y x pos w.hi ws

structure Column where
  sinPos : List Band
  sinNeg : List Band
  cosPos : List Band
  cosNeg : List Band

def columnUnits (c : Column) : ℕ :=
  (bandUnits c.sinPos + bandUnits c.sinNeg) + (bandUnits c.cosPos + bandUnits c.cosNeg)

def columnCheck (i j quota : ℕ) (c : Column) : Bool :=
  let r := cell i
  let y := cell j
  let x := cell (63-j)
  bandsCheck r y x true 0 c.sinPos && bandsCheck r y x false 0 c.sinNeg &&
    bandsCheck r x y true 0 c.cosPos && bandsCheck r x y false 0 c.cosNeg &&
    decide (quota  ≤  columnUnits c)

def rowCheck (i quota j : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck i j quota c && rowCheck i quota (j+1) cs

/-- The same lower bound in height ticks applies to all 32 angle cells. -/
inductive Row (i quota : ℕ) : Prop where
  | checked (cs : List Column) (size : cs.length = 32) (ok : rowCheck i quota 0 cs = true)

private theorem exists_column_aux {i quota k : ℕ} (cs : List Column)
    (hc : rowCheck i quota k cs = true) (j : ℕ) (hl : k  ≤  j) (hu : j < k + cs.length) :
    ∃ c, columnCheck i j quota c = true := by
  induction cs generalizing k with
  | nil => simp at hu; omega
  | cons c tail ih =>
    have ok : columnCheck i k quota c = true ∧ rowCheck i quota (k+1) tail = true := by
      simpa only [rowCheck, Bool.and_eq_true] using hc
    by_cases he : j=k
    · subst j; exact ⟨c,ok.1⟩
    · exact ih ok.2 (by omega) (by simp only [List.length_cons] at hu; omega)

theorem Row.exists_column {i quota : ℕ} (row : Row i quota) (j : ℕ) (hj : j < 32) :
    ∃ c, columnCheck i j quota c = true := by
  obtain ⟨cs, size, ok⟩ := row
  exact exists_column_aux cs ok j (Nat.zero_le j) (by simpa only [Nat.zero_add,size] using hj)

end EHP.Certificates.QuinticQuarter

namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band bandUnits quarter)

/-- Endpoints of a subbox in the angular coordinate and two Cartesian
coefficient coordinates. The latter are in units of 1/32, centered at 16. -/
structure Box where
  yl : ℕ
  yu : ℕ
  sl : ℕ
  su : ℕ
  kl : ℕ
  ku : ℕ
  deriving Inhabited

def root : Box := ⟨0,32,0,32,0,32⟩
def grid (i : ℕ) : ℤ := 2048*(i:ℤ)-32768
def coordSpan (l u : ℕ) : IntSpan := ⟨grid l,grid u⟩
def arcSpan (l u : ℕ) : IntSpan :=
  ⟨max 0 (quarter (4*l)-2), min 65536 (quarter (4*u)+2)⟩

/-- Lower coefficients of the sextic in ticks t = 512h. The common
positive multiplier for the value of the discriminant is 27·65536⁷·512⁶. -/
def poly (y x s k r : IntSpan) : HeightSextic :=
  let S : ℤ := 65536
  let j := (y.mul k).sub (x.mul s)
  let j₂ := j.square
  let A := 27*S^3*(r.mul y).square.lo + 4*(y.mul (j.mul j₂)).lo
  let B := 54*S^4*((r.mul y).mul s).lo
  let C := 27*S^5*s.square.lo-36*S^3*j₂.hi
  let D := 108*S^5*(r.mul x).lo
  let E := 108*S^6*k.lo
  ⟨A*512^6,B*512^5,C*512^4,D*512^3,E*512^2,-108*S^7⟩

def bandCheck (p : HeightSextic) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws => decide (prev  ≤  w.lo ∧ w.lo < w.hi) && p.positive w && bandCheck p w.hi ws

structure Witness where
  firstPos : List Band
  firstNeg : List Band
  secondPos : List Band
  secondNeg : List Band

def Witness.units (v : Witness) : ℕ :=
  (bandUnits v.firstPos + bandUnits v.firstNeg) + (bandUnits v.secondPos + bandUnits v.secondNeg)

def leafCheck (i quota : ℕ) (b : Box) (v : Witness) : Bool :=
  let r := QuinticQuarter.cell i
  let y := arcSpan b.yl b.yu
  let x := arcSpan (64-b.yu) (64-b.yl)
  let s := coordSpan b.sl b.su
  let k := coordSpan b.kl b.ku
  decide (b.yl  ≤  b.yu ∧ b.yu  ≤  32 ∧ quota  ≤  v.units) &&
    bandCheck (poly y x s k r) 0 v.firstPos &&
    bandCheck (poly y x s k r.neg) 0 v.firstNeg &&
    bandCheck (poly x y s k.neg r) 0 v.secondPos &&
    bandCheck (poly x y s k.neg r.neg) 0 v.secondNeg

inductive Tree where
  | leaf (v : Witness)
  | angle (cut : ℕ) (left right : Tree)
  | realPart (cut : ℕ) (left right : Tree)
  | imagPart (cut : ℕ) (left right : Tree)

def Tree.check (i quota : ℕ) (b : Box) : Tree → Bool
  | .leaf v => leafCheck i quota b v
  | .angle m p q => p.check i quota {b with yu:=m} && q.check i quota {b with yl:=m}
  | .realPart m p q => p.check i quota {b with ku:=m} && q.check i quota {b with kl:=m}
  | .imagPart m p q => p.check i quota {b with su:=m} && q.check i quota {b with sl:=m}

def Covered (i quota : ℕ) (b : Box) : Prop := ∃ tree : Tree, tree.check i quota b = true

end EHP.Certificates.QuinticHalf

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

private theorem phase_add_alpha (α β f g θ h : ℝ) :
    cubicPhaseTest 5 (α+Real.pi) β f g θ h = cubicPhaseTest 5 α β f g θ h := by
  unfold cubicPhaseTest
  rw [show 5*θ+(α+Real.pi)=5*θ+α+Real.pi by ring,
    show (5-3)*θ+(α+Real.pi)+β=(5-3)*θ+α+β+Real.pi by ring,
    show (5-2)*θ+(α+Real.pi)=(5-2)*θ+α+Real.pi by ring]
  simp only [Real.sin_add_pi,Real.cos_add_pi]
  ring

private theorem phase_add_beta (α β f g θ h : ℝ) :
    cubicPhaseTest 5 α (β+Real.pi) f g θ h = cubicPhaseTest 5 α β f g θ (-h) := by
  unfold cubicPhaseTest
  rw [show (5-3)*θ+α+(β+Real.pi)=(5-3)*θ+α+β+Real.pi by ring,Real.sin_add_pi]
  ring

private theorem phase_reflection (α β f g θ h : ℝ) :
    cubicPhaseTest 5 (-α) (-β) f g (Real.pi-θ) h = cubicPhaseTest 5 α β f g θ h := by
  have s₅ (x : ℝ) : Real.sin (5*Real.pi-x)=Real.sin x := by
    have ht := Real.sin_nat_mul_pi_sub x 5
    norm_num at ht
    exact ht
  have c₅ (x : ℝ) : Real.cos (5*Real.pi-x)= -Real.cos x := by
    have ht := Real.cos_nat_mul_pi_sub x 5
    norm_num at ht
    exact ht
  have s₃ (x : ℝ) : Real.sin (3*Real.pi-x)=Real.sin x := by
    have ht := Real.sin_nat_mul_pi_sub x 3
    norm_num at ht
    exact ht
  have s₂ (x : ℝ) : Real.sin (2*Real.pi-x)= -Real.sin x := by
    simpa using Real.sin_nat_mul_pi_sub x 2
  have c₂ (x : ℝ) : Real.cos (2*Real.pi-x)=Real.cos x := by
    simpa using Real.cos_nat_mul_pi_sub x 2
  unfold cubicPhaseTest
  norm_num only [show (5:ℝ)-3=2 by norm_num,show (5:ℝ)-2=3 by norm_num]
  rw [show 5*(Real.pi-θ)+ -α=5*Real.pi-(5*θ+α) by ring,
    show 3*(Real.pi-θ)+ -α=3*Real.pi-(3*θ+α) by ring,
    show 2*(Real.pi-θ)+ -α+ -β=2*Real.pi-(2*θ+α+β) by ring,
    show 2*(Real.pi-θ)=2*Real.pi-(2*θ) by ring]
  simp only [s₅,c₅,s₃,s₂,c₂]
  ring

theorem quintic_phase_area_periodic_alpha (β f g : ℝ) :
    Function.Periodic (fun α => quinticPhaseArea α β f g) Real.pi := by
  intro α
  simp only [quinticPhaseArea,phase_add_alpha]

theorem quintic_phase_area_periodic_beta (α f g : ℝ) :
    Function.Periodic (fun β => quinticPhaseArea α β f g) Real.pi := by
  intro β
  simp only [quinticPhaseArea,phase_add_beta]
  apply lintegral_congr
  intro θ
  exact lintegral_neg_eq_self (μ:=volume)
    (fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0)

private theorem reflect_angle_integral (F : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, F (Real.pi-θ))=∫⁻ θ in Icc (0:ℝ) Real.pi, F θ := by
  let S := Icc (0:ℝ) Real.pi
  calc
    _ = ∫⁻ θ : ℝ, S.indicator F (Real.pi-θ) := by
      rw [←lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro θ
      have h : Real.pi-θ∈S ↔ θ∈S := by
        change (0 ≤ Real.pi-θ ∧ Real.pi-θ ≤ Real.pi) ↔ (0 ≤ θ ∧ θ ≤ Real.pi)
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      simp only [Set.indicator_apply,h,S]
    _ = ∫⁻ θ : ℝ, S.indicator F θ := lintegral_sub_left_eq_self _ _
    _ = _ := lintegral_indicator measurableSet_Icc F

theorem quintic_phase_area_reflect (α β f g : ℝ) :
    quinticPhaseArea (-α) (-β) f g=quinticPhaseArea α β f g := by
  have h (θ h : ℝ) : cubicPhaseTest 5 (-α) (-β) f g θ h =
      cubicPhaseTest 5 α β f g (Real.pi-θ) h := by
    simpa only [sub_sub_cancel] using phase_reflection α β f g (Real.pi-θ) h
  simp only [quinticPhaseArea,h]
  exact reflect_angle_integral
    (fun θ => ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0)

/-- A single representative of the phases works for every pair of coefficient sizes. -/
theorem quintic_phase_representative (α β : ℝ) :
    ∃ a ∈ Icc (0:ℝ) (Real.pi/2), ∃ b ∈ Icc (0:ℝ) Real.pi,
      ∀ f g, quinticPhaseArea α β f g=quinticPhaseArea a b f g := by
  let a := toIcoMod Real.pi_pos 0 α
  let b := toIcoMod Real.pi_pos 0 β
  have ha : a∈Ico (0:ℝ) Real.pi := toIcoMod_mem_Ico' Real.pi_pos _
  have hb : b∈Ico (0:ℝ) Real.pi := toIcoMod_mem_Ico' Real.pi_pos _
  have hred (f g : ℝ) : quinticPhaseArea α β f g=quinticPhaseArea a b f g := by
    dsimp [a,b]
    rw [←self_sub_toIcoDiv_zsmul,←self_sub_toIcoDiv_zsmul]
    exact (((quintic_phase_area_periodic_beta _ f g).sub_zsmul_eq _).trans
      ((quintic_phase_area_periodic_alpha β f g).sub_zsmul_eq _)).symm
  by_cases h : a ≤ Real.pi/2
  · exact ⟨a,⟨ha.1,h⟩,b,⟨hb.1,hb.2.le⟩,hred⟩
  · refine ⟨Real.pi-a,⟨sub_nonneg.mpr ha.2.le,by linarith only [lt_of_not_ge h]⟩,
      Real.pi-b,⟨sub_nonneg.mpr hb.2.le,sub_le_self _ hb.1⟩,?_⟩
    intro f g
    rw [hred,←quintic_phase_area_reflect a b,show Real.pi-a= -a+Real.pi by ring,
      show Real.pi-b= -b+Real.pi by ring]
    exact (((quintic_phase_area_periodic_beta _ f g) (-b)).trans
      ((quintic_phase_area_periodic_alpha (-b) f g) (-a))).symm

end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- The part of the cubic slice test that survives at zero constant term.
It is a cubic polynomial in the square of the height. -/
def cubicEvenSlice (n α f θ h : ℝ) : ℝ :=
  4/27*Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))^3 +
  h^2*((f*Real.sin (2*θ))^2-4/3*(f*Real.sin ((n-2)*θ+α))^2) +
  4*h^4*f*Real.cos (2*θ)-4*h^6

private theorem phase_even_expansion (n α β f g θ h : ℝ) :
    let y := Real.sin (n*θ+α)
    let c := g*Real.sin ((n-3)*θ+α+β)
    let b := 2*h*f*Real.sin (2*θ)*y+4*h^3*Real.cos (n*θ+α)
    cubicPhaseTest n α β f g θ h=cubicEvenSlice n α f θ h+c*b+(c*y)^2 := by
  dsimp [cubicPhaseTest,cubicEvenSlice]
  ring

/-- Completing the square in the constant coefficient of the slice.
The remaining term is the cube of its depressed cubic's linear coefficient,
up to the explicit positive factor. -/
theorem cubic_phase_square_identity (n α β f g θ h : ℝ) :
    let y := Real.sin (n*θ+α)
    let c := g*Real.sin ((n-3)*θ+α+β)
    let b := 2*h*f*Real.sin (2*θ)*y+4*h^3*Real.cos (n*θ+α)
    4*y^2*cubicPhaseTest n α β f g θ h =
      (2*y^2*c+b)^2+16/27*(y*(f*Real.sin ((n-2)*θ+α))-3*h^2)^3 := by
  dsimp only
  rw [phase_even_expansion]
  dsimp [cubicEvenSlice]
  rw [show (n-2)*θ+α=(n*θ+α)-2*θ by ring,Real.sin_sub]
  linear_combination -(16*h^6)*(Real.sin_sq_add_cos_sq (n*θ+α))

/-- This condition on the leading and linear terms forces a positive
discriminant for every constant coefficient of the slice. -/
theorem cubic_phase_positive_of_slope (n α β f g θ h : ℝ)
    (hs : 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))) :
    0<cubicPhaseTest n α β f g θ h := by
  have hh := cubic_phase_square_identity n α β f g θ h
  dsimp only at hh
  have hprod : 0 < 4*(Real.sin (n*θ+α))^2 * cubicPhaseTest n α β f g θ h := by
    rw [hh]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hs) 3))
  by_contra! he
  exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)

private theorem cubic_pair_positive (n α β f g θ h : ℝ)
    (he : 0<cubicEvenSlice n α f θ h) :
    0<cubicPhaseTest n α β f g θ h ∨ 0<cubicPhaseTest n α β f g θ (-h) := by
  rw [phase_even_expansion,phase_even_expansion]
  have hsym : cubicEvenSlice n α f θ (-h)=cubicEvenSlice n α f θ h := by
    unfold cubicEvenSlice; ring
  rw [hsym]
  by_contra! hz
  nlinarith only [he,hz.1,hz.2,sq_nonneg
    (g*Real.sin ((n-3)*θ+α+β)*Real.sin (n*θ+α))]

private theorem phase_measurable_height (n α β f g θ : ℝ) :
    Measurable (fun h : ℝ => if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) := by
  have hcont : Continuous (fun h => cubicPhaseTest n α β f g θ h) := by unfold cubicPhaseTest; fun_prop
  exact Measurable.ite (isOpen_lt continuous_const hcont).measurableSet measurable_const measurable_const

/-- At heights h and -h, the even part alone can certify one intersection
loss. The slope condition certifies two, independently of both g and β. -/
theorem cubic_pair_indicator_bound (n α β f g θ h : ℝ) :
    (if 0<cubicEvenSlice n α f θ h then (1:ℝ≥0∞) else 0) +
      (if 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α)) then (1:ℝ≥0∞) else 0)  ≤ 
    (if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      (if 0<cubicPhaseTest n α β f g θ (-h) then (1:ℝ≥0∞) else 0) := by
  by_cases hs : 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))
  · have hp := cubic_phase_positive_of_slope n α β f g θ h hs
    have hm := cubic_phase_positive_of_slope n α β f g θ (-h) (by simpa only [neg_sq] using hs)
    simp only [if_pos hs,if_pos hp,if_pos hm]
    split <;> simp
  · simp only [if_neg hs,add_zero]
    by_cases he : 0<cubicEvenSlice n α f θ h
    · rcases cubic_pair_positive n α β f g θ h he with hp|hm
      · simp [he,hp]
      · simp [he,hm]
    · simp [he]

theorem quintic_phase_area_ge_paired (α β f g : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0<cubicEvenSlice 5 α f θ h then (1:ℝ≥0∞) else 0) +
      (if 3*h^2<Real.sin (5*θ+α)*(f*Real.sin (3*θ+α)) then (1:ℝ≥0∞) else 0))  ≤ 
      quinticPhaseArea α β f g := by
  unfold quinticPhaseArea
  apply lintegral_mono
  intro θ
  let F := fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  calc
    _  ≤  ∫⁻ h in Ioi (0:ℝ), F h+F (-h) := by
      apply lintegral_mono
      intro h
      simpa only [F,show (5:ℝ)-2=3 by norm_num] using
        cubic_pair_indicator_bound 5 α β f g θ h
    _ = _ := by
      rw [lintegral_add_left (phase_measurable_height 5 α β f g θ)]
      exact lintegral_Ioi_add_comp_neg F

end EHP

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace EHP

/-- The term which changes sign when the height is reflected, after factoring
out the constant coefficient of the real cubic slice. -/
def cubicOddFactor (n α f θ h : ℝ) : ℝ :=
  2*h*f*Real.sin (2*θ)*Real.sin (n*θ+α) + 4*h^3*Real.cos (n*θ+α)

/-- At opposite heights the two signs depend on the constant coefficient
only through its absolute value. This identity also holds when either
discriminant vanishes. -/
theorem cubic_opposite_sign_counts (n α β f g θ h : ℝ) :
    let E := cubicEvenSlice n α f θ h
    let y := Real.sin (n*θ+α)
    let C := |g*Real.sin ((n-3)*θ+α+β)|
    let B := |cubicOddFactor n α f θ h|
    (if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      (if 0<cubicPhaseTest n α β f g θ (-h) then 1 else 0) =
    (if 0<E+C^2*y^2+C*B then 1 else 0) + (if 0<E+C^2*y^2-C*B then 1 else 0) := by
  dsimp only
  let c := g*Real.sin ((n-3)*θ+α+β)
  let y := Real.sin (n*θ+α)
  let B := cubicOddFactor n α f θ h
  let W := cubicEvenSlice n α f θ h + c^2*y^2
  have hplus : cubicPhaseTest n α β f g θ h = W+c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  have hminus : cubicPhaseTest n α β f g θ (-h) = W-c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  rw [hplus,hminus,sq_abs,←abs_mul]
  change _ = (if 0<W+|c*B| then 1 else 0) + (if 0<W-|c*B| then 1 else 0)
  rcases le_total 0 (c*B) with hs|hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs,←sub_eq_add_neg,sub_neg_eq_add,add_comm]

/-- For C in [a,b], the lower of the two signed discriminants is positive
throughout the interval if its three quadratic Bernstein coefficients are
positive. The interval may consist of a single point. -/
theorem cubic_constant_interval_positive (E Y B a b C : ℝ)
    (hC : C ∈ Icc a b) (h₀ : 0<E+a^2*Y-a*B)
    (h₁ : 0<2*E+2*a*b*Y-(a+b)*B) (h₂ : 0<E+b^2*Y-b*B) :
    0<E+C^2*Y-C*B := by
  rcases eq_or_lt_of_le (hC.1.trans hC.2) with he|he
  · have hc : C=a := le_antisymm (hC.2.trans he.ge) hC.1
    simpa only [hc] using h₀
  have hid : (b-a)^2*(E+C^2*Y-C*B) =
      (b-C)^2*(E+a^2*Y-a*B) +
      ((b-C)*(C-a))*(2*E+2*a*b*Y-(a+b)*B) +
      (C-a)^2*(E+b^2*Y-b*B) := by ring
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hC.2) (sub_nonneg.mpr hC.1)) h₁.le
  have hp : 0 < (b-a)^2*(E+C^2*Y-C*B) := by
    rw [hid]
    rcases eq_or_lt_of_le hC.1 with h|h
    · have hb : 0<b-C := by linarith only [h,he]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_pos hb) h₀) hn) (mul_nonneg (sq_nonneg _) h₂.le)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (sq_nonneg _) h₀.le) hn)
        (mul_pos (sq_pos_of_pos (sub_pos.mpr h)) h₂)
  exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- The other sign is increasing as a function of the nonnegative
magnitude of the constant coefficient. -/
theorem cubic_constant_one_lower (E Y B a C : ℝ) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hC : a ≤ C) : E+a^2*Y+a*B  ≤  E+C^2*Y+C*B := by
  have hs := pow_le_pow_left₀ ha hC 2
  linarith only [mul_le_mul_of_nonneg_right hs hY,mul_le_mul_of_nonneg_right hC hB]

/-- A half-line of constant coefficients is admissible once the decreasing
sign has passed the vertex of its quadratic. -/
theorem cubic_constant_tail_lower (E Y B a C : ℝ) (hY : 0 ≤ Y) (hC : a ≤ C)
    (hs : B ≤ 2*a*Y) : E+a^2*Y-a*B  ≤  E+C^2*Y-C*B := by
  have ht : 0 ≤ (C+a)*Y-B := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hC) hY]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hC) ht]

end EHP

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace EHP

/-- The width of a quintic slice as a function of the magnitude of its
constant coefficient. The two terms count opposite heights. -/
def quinticMagnitudeWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ),
    let E := cubicEvenSlice 5 α f θ h
    let y := Real.sin (5*θ+α)
    let b := |cubicOddFactor 5 α f θ h|
    (if 0 < E + r^2*y^2 + r*b then (1:ℝ≥0∞) else 0) +
    (if 0 < E + r^2*y^2 - r*b then (1:ℝ≥0∞) else 0)

theorem quintic_slice_eq_magnitude_width_scaled (α β f g θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |g*Real.sin (2*θ+(α+β))| := by
  let F (h : ℝ) : ℝ≥0∞ := if 0 < cubicPhaseTest 5 α β f g θ h then 1 else 0
  have hc : Continuous (fun h => cubicPhaseTest 5 α β f g θ h) := by unfold cubicPhaseTest; fun_prop
  have hm : Measurable F :=
    Measurable.ite (isOpen_lt continuous_const hc).measurableSet measurable_const measurable_const
  change (∫⁻ h, F h) = _
  rw [← lintegral_Ioi_add_comp_neg F, ← lintegral_add_left hm]
  apply lintegral_congr
  intro h
  simpa only [F,show (5:ℝ)-3=2 by norm_num, add_assoc] using
    cubic_opposite_sign_counts 5 α β f g θ h

theorem quintic_slice_eq_magnitude_width (α β f θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |Real.sin (2*θ+(α+β))| := by
  simpa only [one_mul] using quintic_slice_eq_magnitude_width_scaled α β f 1 θ

/-- Directions separated by a right angle have the same absolute constant
coefficient. A single radial variable therefore controls both widths. -/
def quinticPairedWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  quinticMagnitudeWidth α f θ r + quinticMagnitudeWidth α f (θ+Real.pi/2) r

theorem quintic_phase_area_eq_paired_width (α β f : ℝ) :
    quinticPhaseArea α β f 1 =
      ∫⁻ θ in Icc (0:ℝ) (Real.pi/2),
        quinticPairedWidth α f θ |Real.sin (2*θ+(α+β))| := by
  let W (θ : ℝ) := ∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0
  have hc : Continuous (fun t : ℝ × ℝ => cubicPhaseTest 5 α β f 1 t.1 t.2) := by
    unfold cubicPhaseTest; fun_prop
  have hm : Measurable W := (Measurable.ite (isOpen_lt continuous_const hc).measurableSet
    (measurable_const (a := (1:ℝ≥0∞))) (measurable_const (a := (0:ℝ≥0∞)))).lintegral_prod_right
  change (∫⁻ θ in Icc (0:ℝ) Real.pi, W θ) = _
  conv_lhs => rw [show Real.pi=2*(Real.pi/2) by ring, lintegral_Icc_double _ _ (by positivity),
    ← lintegral_add_left hm]
  apply lintegral_congr
  intro θ
  simp only [W,quinticPairedWidth,quintic_slice_eq_magnitude_width,
    show 2*(θ+Real.pi/2)+(α+β)=(2*θ+(α+β))+Real.pi by ring,Real.sin_add_pi,abs_neg]

end EHP

noncomputable section
open Set
namespace EHP.Certificates.QuinticQuarter

open QuinticPaired (quarter quarter_valid)

def edge (i : ℕ) : ℝ := (i:ℝ)*(Real.pi/128)

theorem edge_mono : Monotone edge := by
  intro i j hij
  have h : (i:ℝ)  ≤  j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem edge_zero : edge 0 = 0 := by simp [edge]
theorem edge_last : edge 64 = Real.pi/2 := by unfold edge; norm_num; ring

theorem edge_quadrant (i : ℕ) (hi : i  ≤  64) : edge i ∈ Icc (0:ℝ) (Real.pi/2) := by
  exact ⟨edge_zero ▸ edge_mono (Nat.zero_le i), edge_last ▸ edge_mono hi⟩

theorem endpoint_approx (i : ℕ) (hi : i  ≤  64) :
    |65536*Real.sin (edge i) - (quarter (4*i):ℝ)|  ≤  2 := by
  have H := QuinticSineGrid.sample_correct quarter quarter_valid (4*i)
  have hk : 4*i ≤ 256 := by omega
  have hmod : 4*i%1024=4*i := Nat.mod_eq_of_lt (by omega)
  have he : QuinticSineGrid.angle (4*i)=edge i := by
    simp only [QuinticSineGrid.angle,edge,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simpa only [he,QuinticSineGrid.sample,hmod,if_pos hk] using H

theorem cell_contains (i : ℕ) (hi : i < 64) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (hb : r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    (cell i).Contains (65536*r) := by
  have hl := (abs_le.mp (endpoint_approx i hi.le)).1
  have hu := (abs_le.mp (endpoint_approx (i+1) hi)).2
  simp only [cell,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hr.1], by linarith only [hl,hb.1]⟩,
    ⟨by linarith only [hr.2], by linarith only [hu,hb.2]⟩⟩

private theorem sin_cell (i : ℕ) (hi : i < 64) (t : ℝ) (ht : t∈Icc (edge i) (edge (i+1))) :
    (cell i).Contains (65536*Real.sin t) := by
  have h0 := (edge_quadrant i hi.le).1
  have h1 := (edge_quadrant (i+1) hi).2
  have ht0 := h0.trans ht.1
  have ht1 := ht.2.trans h1
  apply cell_contains i hi
  · exact ⟨Real.sin_nonneg_of_mem_Icc ⟨ht0, by linarith only [ht1,Real.pi_pos]⟩,Real.sin_le_one _⟩
  · exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0,Real.pi_pos]) ht1 ht.1,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht0,Real.pi_pos]) h1 ht.2⟩

private theorem quarter_cell (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/4)) :
    ∃ j < 32, (cell j).Contains (65536*Real.sin t) ∧
      (cell (63-j)).Contains (65536*Real.cos t) := by
  obtain ⟨j,hj,lo,hi⟩ := EHP.exists_closed_strip_cell 32 (by decide) (Real.pi/128) t ht.1 (by
    norm_num only [Nat.cast_ofNat]; linarith only [ht.2])
  refine ⟨j,hj,sin_cell j (by omega) t ⟨lo,hi⟩,?_⟩
  rw [←Real.sin_pi_div_two_sub t]
  apply sin_cell (63-j) (by omega)
  simp only [edge,Nat.cast_sub (by omega : j ≤ 63),Nat.cast_add_one,Nat.cast_ofNat] at lo hi ⊢
  constructor <;> linarith only [lo,hi]

/-- A direction has a representative in the first eighth of a turn, up to
interchanging the absolute sine and cosine. The endpoint cases are included. -/
theorem phase_octant (ψ : ℝ) :
    ∃ t ∈ Icc (0:ℝ) (Real.pi/4),
      (Real.sin t = |Real.sin ψ| ∧ Real.cos t = |Real.cos ψ|) ∨
      (Real.sin t = |Real.cos ψ| ∧ Real.cos t = |Real.sin ψ|) := by
  let t := Real.arcsin |Real.sin ψ|
  have ht0 : 0 ≤ t := Real.arcsin_nonneg.mpr (abs_nonneg _)
  have ht1 : t ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hs : Real.sin t = |Real.sin ψ| := Real.sin_arcsin (by linarith only [abs_nonneg (Real.sin ψ)])
    (Real.abs_sin_le_one ψ)
  have hc : Real.cos t = |Real.cos ψ| := by
    apply (sq_eq_sq₀ (Real.cos_arcsin_nonneg _) (abs_nonneg _)).mp
    have he := Real.sin_sq_add_cos_sq t
    rw [hs,sq_abs] at he
    rw [sq_abs]
    linarith only [he,Real.sin_sq_add_cos_sq ψ]
  by_cases hsmall : t  ≤  Real.pi/4
  · exact ⟨t,⟨ht0,hsmall⟩,Or.inl ⟨hs,hc⟩⟩
  · exact ⟨Real.pi/2-t,⟨by linarith only [ht1],by linarith only [hsmall]⟩,
      Or.inr ⟨(Real.sin_pi_div_two_sub t).trans hc,(Real.cos_pi_div_two_sub t).trans hs⟩⟩

theorem phase_cells (ψ : ℝ) :
    ∃ j < 32,
      ((cell j).Contains (65536*|Real.sin ψ|) ∧ (cell (63-j)).Contains (65536*|Real.cos ψ|)) ∨
      ((cell j).Contains (65536*|Real.cos ψ|) ∧ (cell (63-j)).Contains (65536*|Real.sin ψ|)) := by
  obtain ⟨t,ht,h⟩ := phase_octant ψ
  obtain ⟨j,hj,hy,hx⟩ := quarter_cell t ht
  refine ⟨j,hj,?_⟩
  rcases h with ⟨hs,hc⟩ | ⟨hs,hc⟩
  · exact Or.inl (by simpa only [hs,hc] using And.intro hy hx)
  · exact Or.inr (by simpa only [hs,hc] using And.intro hy hx)

end EHP.Certificates.QuinticQuarter

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Interval Classical
namespace EHP.Certificates.QuinticQuarter

def sineBin (i : ℕ) : Set ℝ := Ioc (Real.sin (edge i)) (Real.sin (edge (i+1)))

theorem bin_disjoint {i j : ℕ} (hi : i < 64) (hj : j < 64) (hne : i  ≠  j) :
    Disjoint (sineBin i) (sineBin j) := by
  have step {a b : ℕ} (hab : a < b) (hb : b < 64) :
      Real.sin (edge (a+1))  ≤  Real.sin (edge b) := by
    apply Real.monotoneOn_sin _ _ (edge_mono hab)
    · have e := edge_quadrant (a+1) (Nat.le_trans hab hb.le)
      exact ⟨by linarith only [e.1,Real.pi_pos],e.2⟩
    · have e := edge_quadrant b hb.le
      exact ⟨by linarith only [e.1,Real.pi_pos],e.2⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact Ioc_disjoint_Ioc_of_le (step h hj)
  · exact (Ioc_disjoint_Ioc_of_le (step h hi)).symm

private def binProbe (i : ℕ) (v : ℝ) : ℝ := if |Real.sin v| ∈ sineBin i then 1 else 0

private theorem probe_int (i : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t => binProbe i (g t)) volume a b := by
  have hset : MeasurableSet {t | |Real.sin (g t)| ∈ sineBin i} :=
    measurableSet_Ioc.preimage ((Real.continuous_sin.comp hg).abs.measurable)
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    (Measurable.ite hset measurable_const measurable_const).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  by_cases h : |Real.sin (g t)| ∈ sineBin i <;> simp [binProbe,h]

private theorem probe_quadrant (i : ℕ) (hi : i < 64) :
    (∫ t in (0:ℝ)..(Real.pi/2), binProbe i t) = Real.pi/128 := by
  let J := Ioc (edge i) (edge (i+1))
  have hp : 0  ≤  Real.pi/2 := by positivity
  have hlow := edge_quadrant i hi.le
  have hupp := edge_quadrant (i+1) hi
  have hsub : J ⊆ Ioc (0:ℝ) (Real.pi/2) := fun t h => ⟨hlow.1.trans_lt h.1,h.2.trans hupp.2⟩
  have hsin (t : ℝ) (h : t ∈ Icc (0:ℝ) (Real.pi/2)) :
      |Real.sin t| ∈ sineBin i ↔ t ∈ J := by
    have inRange {x : ℝ} (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
        x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨(neg_nonpos.mpr hp).trans hx.1,hx.2⟩
    rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h.1,by linarith only [h.2,Real.pi_pos]⟩)]
    exact and_congr (Real.strictMonoOn_sin.lt_iff_lt (inRange hlow) (inRange h))
      (Real.strictMonoOn_sin.le_iff_le (inRange h) (inRange hupp))
  have he : EqOn (binProbe i) (J.indicator (fun _ => (1:ℝ))) (uIcc 0 (Real.pi/2)) := by
    intro t ht
    rw [uIcc_of_le hp] at ht
    simp only [binProbe,Set.indicator_apply,hsin t ht]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_of_le hp,
    setIntegral_indicator (show MeasurableSet J from measurableSet_Ioc),inter_eq_right.mpr hsub,
    setIntegral_const,Real.volume_real_Ioc_of_le (edge_mono (Nat.le_succ i)),smul_eq_mul,mul_one]
  simp only [edge,Nat.cast_add_one]
  ring

/-- The angular mass of a radial sine bin is independent of the phase shift.
Half-open bins partition the nonzero radial values without double counting. -/
theorem bin_lintegral (i : ℕ) (hi : i < 64) (δ : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) (Real.pi/2),
      if |Real.sin (2*θ+δ)| ∈ sineBin i then (1:ℝ≥0∞) else 0) = ENNReal.ofReal (Real.pi/128) := by
  let F := binProbe i
  have hp : Function.Periodic F Real.pi := by intro t; simp [F,binProbe,Real.sin_add_pi]
  have hsym (t : ℝ) : F (Real.pi-t)=F t := by simp [F,binProbe,Real.sin_pi_sub]
  have hiF (a b : ℝ) : IntervalIntegrable F volume a b := probe_int i continuous_id a b
  have hshift := hp.intervalIntegral_add_eq δ 0
  simp only [zero_add] at hshift
  have href := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) F Real.pi
  simp only [hsym,show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at href
  have hq : (∫ θ in (0:ℝ)..(Real.pi/2), F θ) = Real.pi/128 := probe_quadrant i hi
  have hmain : (∫ θ in (0:ℝ)..(Real.pi/2), F (2*θ+δ)) = Real.pi/128 := by
    rw [intervalIntegral.integral_comp_mul_add F (by norm_num : (2:ℝ) ≠ 0),
      mul_zero,zero_add,show 2*(Real.pi/2)+δ=δ+Real.pi by ring,hshift,
      ←intervalIntegral.integral_add_adjacent_intervals (hiF 0 (Real.pi/2)) (hiF (Real.pi/2) Real.pi),
      ←href,hq,smul_eq_mul]
    ring
  have hH := probe_int i (by fun_prop : Continuous (fun θ : ℝ => 2*θ+δ)) 0 (Real.pi/2)
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ:=volume)
    (by positivity : 0  ≤  Real.pi/2)).mp hH
  have hnon (θ : ℝ) : 0  ≤  F (2*θ+δ) := by unfold F binProbe; split <;> norm_num
  have hconvert := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnon)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi/2)] at hconvert
  change ENNReal.ofReal (∫ θ in (0:ℝ)..(Real.pi/2), F (2*θ+δ)) = _ at hconvert
  rw [hmain] at hconvert
  rw [hconvert]
  apply lintegral_congr
  intro θ
  by_cases h : |Real.sin (2*θ+δ)| ∈ sineBin i <;> simp [binProbe,h]

end EHP.Certificates.QuinticQuarter

noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace EHP
open Certificates.QuinticQuarter (edge sineBin)

/-- The closed cells include both 0 and 1. The integration itself uses
the disjoint half-open cells of the same mesh. -/
theorem quintic_radius_in_closed_bin (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ i < 64, r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1))) := by
  let t := Real.arcsin r
  have ht₀ : 0  ≤  t := Real.arcsin_nonneg.mpr hr.1
  have ht₁ : t  ≤  Real.pi/2 := Real.arcsin_le_pi_div_two _
  have ht : Real.sin t = r := Real.sin_arcsin (by linarith only [hr.1]) hr.2
  obtain ⟨i,hi,hl,hu⟩ := exists_closed_strip_cell 64 (by decide) (Real.pi/128) t ht₀
    (by norm_num only [Nat.cast_ofNat]; linarith only [ht₁])
  have hl₀ := (Certificates.QuinticQuarter.edge_quadrant i hi.le).1
  have hu₁ := (Certificates.QuinticQuarter.edge_quadrant (i+1) hi).2
  refine ⟨i,hi,?_⟩
  rw [←ht]
  exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hl₀,Real.pi_pos]) ht₁ hl,
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht₀,Real.pi_pos]) hu₁ hu⟩

/-- Separate a lower bound for the paired width into an angular term and
a list of radial weights. Each radial cell has the same angular mass
for every second phase. The constant on the right permits signed lower
weights after shifting them by a common amount. -/
theorem quintic_radial_weights_lower (α β f : ℝ) (U : ℝ → ℝ≥0∞)
    (v : ℕ → ℝ≥0∞) (offset : ℝ≥0∞) (hU : Measurable U)
    (hrow : ∀ t ∈ Icc (0:ℝ) (Real.pi/2), ∀ i < 64, ∀ r ∈ Icc (0:ℝ) 1,
      r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1))) →
      U t + v i  ≤  quinticPairedWidth α f t r + offset) :
    (∫⁻ t in Icc (0:ℝ) (Real.pi/2), U t) +
      (∑ i ∈ Finset.range 64, v i) * ENNReal.ofReal (Real.pi/128)  ≤ 
    quinticPhaseArea α β f 1 + offset * ENNReal.ofReal (Real.pi/2) := by
  let J := Icc (0:ℝ) (Real.pi/2)
  let r (t : ℝ) := |Real.sin (2*t+(α+β))|
  let hit (i : ℕ) (t : ℝ) : ℝ≥0∞ := if r t ∈ sineBin i then 1 else 0
  have hr (t : ℝ) : r t ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,Real.abs_sin_le_one _⟩
  have hhit (i : ℕ) : Measurable (hit i) := by
    have hc : Continuous r := by dsimp [r]; fun_prop
    exact Measurable.ite (measurableSet_Ioc.preimage hc.measurable) measurable_const measurable_const
  have hpoint (t : ℝ) (ht : t ∈ J) :
      U t + ∑ i ∈ Finset.range 64, v i * hit i t  ≤  quinticPairedWidth α f t (r t) + offset := by
    by_cases h : ∃ i ∈ Finset.range 64, r t ∈ sineBin i
    · obtain ⟨i,hi,hm⟩ := h
      have hi' := Finset.mem_range.mp hi
      rw [Finset.sum_eq_single i, show hit i t=1 from if_pos hm, mul_one]
      · exact hrow t ht i hi' _ (hr t) (Ioc_subset_Icc_self hm)
      · intro j hj hji
        have hno : r t ∉ sineBin j := fun hmem => Set.disjoint_left.mp
          (Certificates.QuinticQuarter.bin_disjoint (Finset.mem_range.mp hj) hi' hji) hmem hm
        rw [show hit j t=0 from if_neg hno,mul_zero]
      · exact fun hn => (hn hi).elim
    · have hz (i : ℕ) (hi : i ∈ Finset.range 64) : v i * hit i t = 0 := by
        rw [show hit i t=0 from if_neg (fun hc => h ⟨i,hi,hc⟩),mul_zero]
      rw [Finset.sum_eq_zero hz,add_zero]
      obtain ⟨i,hi,hm⟩ := quintic_radius_in_closed_bin (r t) (hr t)
      exact (le_self_add).trans (hrow t ht i hi _ (hr t) hm)
  let μ : Measure ℝ := volume.restrict J
  have hv (i : ℕ) (hi : i ∈ Finset.range 64) :
      (∫⁻ t, v i * hit i t ∂μ) = v i * ENNReal.ofReal (Real.pi/128) := by
    rw [lintegral_const_mul _ (hhit i)]
    exact congrArg (v i * ·) (Certificates.QuinticQuarter.bin_lintegral i
      (Finset.mem_range.mp hi) (α+β))
  have H : (∫⁻ t, U t + ∑ i ∈ Finset.range 64, v i * hit i t ∂μ)  ≤ 
      ∫⁻ t, quinticPairedWidth α f t (r t) + offset ∂μ :=
    setLIntegral_mono' measurableSet_Icc hpoint
  rw [lintegral_add_left hU, lintegral_finsetSum (μ:=μ) (f:=fun i t => v i * hit i t)
    (Finset.range 64) (fun i _ => measurable_const.mul (hhit i)),Finset.sum_congr rfl hv,
    ← Finset.sum_mul,lintegral_add_right _ measurable_const,lintegral_const] at H
  have hμ : μ univ = ENNReal.ofReal (Real.pi/2) := by
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  rw [hμ] at H
  simpa only [quintic_phase_area_eq_paired_width] using H

end EHP

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- In these coordinates the first coefficient has real and imaginary
parts k and s. The height polynomial has no trigonometric functions. -/
def quinticCartesianTest (y x s k r h : ℝ) : ℝ :=
  let j := y*k-x*s
  (r*y)^2 + 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
    r*(2*h*y*s+4*h^3*x)

def quinticCartesianWidth (y x s k r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ),
    (if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0) +
    (if 0 < quinticCartesianTest y x s k r (-h) then 1 else 0)

private theorem width_neg_first (y x s k r : ℝ) :
    quinticCartesianWidth (-y) x s k r = quinticCartesianWidth y x (-s) k r := by
  have H (h : ℝ) : quinticCartesianTest (-y) x s k r h = quinticCartesianTest y x (-s) k r h := by
    unfold quinticCartesianTest; ring
  simp only [quinticCartesianWidth,H]

private theorem width_neg_second (y x s k r : ℝ) :
    quinticCartesianWidth y (-x) s k r = quinticCartesianWidth y x (-s) k r := by
  have H (h : ℝ) : quinticCartesianTest y (-x) s k r h = quinticCartesianTest y x (-s) k r (-h) := by
    unfold quinticCartesianTest; ring
  unfold quinticCartesianWidth
  apply lintegral_congr
  intro h
  rw [H,H,neg_neg,add_comm]

theorem quintic_magnitude_width_cartesian (α f θ r : ℝ) :
    quinticMagnitudeWidth α f θ r = quinticCartesianWidth (Real.sin (5*θ+α)) (Real.cos (5*θ+α))
      (f*Real.sin (2*θ)) (f*Real.cos (2*θ)) r := by
  let y := Real.sin (5*θ+α)
  let x := Real.cos (5*θ+α)
  let s := f*Real.sin (2*θ)
  let k := f*Real.cos (2*θ)
  have hj : y*k-x*s = f*Real.sin ((5-2)*θ+α) := by
    rw [show (5-2)*θ+α=(5*θ+α)-2*θ by ring,Real.sin_sub]
    dsimp [y,x,s,k]; ring
  have H (h : ℝ) : quinticCartesianTest y x s k r h =
      cubicEvenSlice 5 α f θ h + r^2*y^2 + r*cubicOddFactor 5 α f θ h := by
    dsimp only [quinticCartesianTest]
    rw [hj]
    dsimp [y,x,s,k,cubicEvenSlice,cubicOddFactor]; ring
  have E (h : ℝ) : cubicEvenSlice 5 α f θ (-h) = cubicEvenSlice 5 α f θ h := by
    unfold cubicEvenSlice; ring
  have O (h : ℝ) : cubicOddFactor 5 α f θ (-h) = -cubicOddFactor 5 α f θ h := by
    unfold cubicOddFactor; ring
  change _ = quinticCartesianWidth y x s k r
  unfold quinticMagnitudeWidth quinticCartesianWidth
  apply lintegral_congr
  intro h
  dsimp only
  rw [H,H,E,O,mul_neg,← sub_eq_add_neg]
  rcases le_total 0 (cubicOddFactor 5 α f θ h) with hb|hb
  · rw [abs_of_nonneg hb]
  · rw [abs_of_nonpos hb,mul_neg,←sub_eq_add_neg,sub_neg_eq_add,add_comm]

/-- After pairing the directions, swapping the absolute sine and cosine
has the sole effect of changing the sign of k. A common variable s serves
both directions, also when a trigonometric coordinate vanishes. -/
theorem quintic_paired_width_disk (α f θ r : ℝ) :
    let y := |Real.sin (5*θ+α)|
    let x := |Real.cos (5*θ+α)|
    ∃ s k : ℝ, s^2+k^2 = f^2 ∧
      quinticPairedWidth α f θ r =
        quinticCartesianWidth y x s k r + quinticCartesianWidth x y s (-k) r := by
  dsimp only
  let u := Real.sin (5*θ+α)
  let v := Real.cos (5*θ+α)
  let S := f*Real.sin (2*θ)
  let K := f*Real.cos (2*θ)
  have disk : S^2+K^2=f^2 := by
    dsimp [S,K]; rw [mul_pow,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]
  have pair : quinticPairedWidth α f θ r =
      quinticCartesianWidth u v S K r + quinticCartesianWidth v u S (-K) r := by
    rw [quinticPairedWidth,quintic_magnitude_width_cartesian,quintic_magnitude_width_cartesian,
      show 5*(θ+Real.pi/2)+α=(5*θ+α+Real.pi/2)+2*Real.pi by ring,
      show 2*(θ+Real.pi/2)=2*θ+Real.pi by ring,Real.sin_add_two_pi,Real.cos_add_two_pi,
      Real.sin_add_pi_div_two,Real.cos_add_pi_div_two,Real.sin_add_pi,Real.cos_add_pi,
      mul_neg,mul_neg,width_neg_second,neg_neg]
  change ∃ s k : ℝ, _ ∧ quinticPairedWidth α f θ r =
    quinticCartesianWidth |u| |v| s k r + quinticCartesianWidth |v| |u| s (-k) r
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · exact ⟨S,K,disk,by simpa only [abs_of_nonneg hu,abs_of_nonneg hv] using pair⟩
  · refine ⟨-S,K,by simpa only [neg_sq] using disk,?_⟩
    rw [pair,abs_of_nonneg hu,abs_of_neg (lt_of_not_ge hv),width_neg_second,width_neg_first,neg_neg]
  · refine ⟨-S,K,by simpa only [neg_sq] using disk,?_⟩
    rw [pair,abs_of_neg (lt_of_not_ge hu),abs_of_nonneg hv,width_neg_first,width_neg_second,neg_neg]
  · refine ⟨S,K,disk,?_⟩
    rw [pair,abs_of_neg (lt_of_not_ge hu),abs_of_neg (lt_of_not_ge hv)]
    simp only [width_neg_first,width_neg_second,neg_neg]

end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- A lower test on the positive height axis for a first coefficient of
size at most one quarter. The argument x carries the sign of the cubic term. -/
def quinticQuarterTest (r y x h : ℝ) : ℝ :=
  let A := 2*h*r*y
  let B := 4*h^4
  (r*y)^2 - y/432 - max (A+B/2) (A/2+B)/4 - h^2/12 + 4*r*x*h^3 - 4*h^6

def quinticQuarterHeight (r y x : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ), if 0 < quinticQuarterTest r y x h then (1:ℝ≥0∞) else 0

def quinticOppositeHeights (r y x : ℝ) : ℝ≥0∞ :=
  quinticQuarterHeight r y x + quinticQuarterHeight r y (-x)

private theorem projection_lower (X Y s k : ℝ) (hs : s^2+k^2=1) :
    -max (|X| + |Y| / 2) (|X| / 2+|Y|)  ≤  X*s+Y*k := by
  have hab : (X*s+Y*k)^2  ≤  X^2+Y^2 := by
    have he : (X*s+Y*k)^2+(X*k-Y*s)^2 = (X^2+Y^2)*(s^2+k^2) := by ring
    rw [hs,mul_one] at he
    linarith only [he,sq_nonneg (X*k-Y*s)]
  have bound (a b : ℝ) (ha : 0  ≤  a) (hb : 0  ≤  b) (hle : b ≤ a) :
      a^2+b^2  ≤  (a+b/2)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hle) hb,sq_nonneg b]
  rcases le_total |Y| |X| with h|h
  · have H := bound |X| |Y| (abs_nonneg X) (abs_nonneg Y) h
    rw [sq_abs,sq_abs] at H
    have hm := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ |X| + |Y| / 2)).mp
      ((sq_abs (X*s+Y*k)).le.trans (hab.trans H))
    exact (neg_le_neg (le_max_left _ _)).trans (abs_le.mp hm).1
  · have H := bound |Y| |X| (abs_nonneg Y) (abs_nonneg X) h
    rw [sq_abs,sq_abs,add_comm (Y^2),add_comm |Y|] at H
    have hm := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ |X| / 2+|Y|)).mp
      ((sq_abs (X*s+Y*k)).le.trans (hab.trans H))
    exact (neg_le_neg (le_max_right _ _)).trans (abs_le.mp hm).1

private theorem quarter_signed_lower (α β f θ h : ℝ) (hf : f∈Icc (0:ℝ) (1/4)) :
    let c := Real.sin (2*θ+α+β)
    let y := Real.sin (5*θ+α)
    let k := Real.cos (5*θ+α)
    let A := 2*|h| * |c| * |y|
    let B := 4*h^4
    (|c| * |y|)^2-|y| / 432-max (A+B/2) (A/2+B)/4-h^2/12+4*h^3*c*k-4*h^6  ≤ 
      cubicPhaseTest 5 α β f 1 θ h := by
  dsimp only
  let c := Real.sin (2*θ+α+β)
  let y := Real.sin (5*θ+α)
  let j := Real.sin (3*θ+α)
  let s := Real.sin (2*θ)
  let k := Real.cos (2*θ)
  let X := 2*h*y*c
  let Y := 4*h^4
  let M := max (|X| + |Y| / 2) (|X| / 2+|Y|)
  have hM : 0 ≤ M := (by positivity : 0 ≤ |X| + |Y| / 2).trans (le_max_left _ _)
  have him := projection_lower X Y s k (Real.sin_sq_add_cos_sq (2*θ))
  have hlin : -M/4  ≤  f*(X*s+Y*k) := by
    nlinarith only [mul_le_mul_of_nonneg_left him hf.1, mul_le_mul_of_nonneg_right hf.2 hM]
  have hj : |j| ≤ 1 := Real.abs_sin_le_one _
  have hj₃ : |j^3| ≤ 1 := by simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 3
  have hf₃ := pow_le_pow_left₀ hf.1 hf.2 3
  have hterm : |f^3*y*j^3|  ≤  (1/4)^3*|y| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hf.1 3)]
    calc
      _  ≤  (f^3 * |y|) * 1 := mul_le_mul_of_nonneg_left hj₃ (mul_nonneg (pow_nonneg hf.1 _) (abs_nonneg y))
      _  ≤  _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_right hf₃ (abs_nonneg y)
  have hj₂ : j^2  ≤  1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 2
  have hfj : f^2*j^2  ≤  (1/4)^2 := by
    calc
      _  ≤  f^2*1 := mul_le_mul_of_nonneg_left hj₂ (sq_nonneg f)
      _  ≤  _ := by simpa only [mul_one] using pow_le_pow_left₀ hf.1 hf.2 2
  have hquad := mul_le_mul_of_nonneg_left hfj (sq_nonneg h)
  have hrepr : cubicPhaseTest 5 α β f 1 θ h = (|c| * |y|)^2+
      4/27*(f^3*y*j^3)+f*(X*s+Y*k)+h^2*f^2*s^2-4/3*h^2*f^2*j^2+
      4*h^3*c*Real.cos (5*θ+α)-4*h^6 := by
    rw [mul_pow,sq_abs,sq_abs]
    norm_num [cubicPhaseTest,X,Y,c,y,j,s,k] <;> ring
  have hX : |X| = 2 * |h| * |c| * |y| := by
    norm_num [X, abs_mul] <;> ring
  have hY : |Y|=4*h^4 := abs_of_nonneg (by dsimp [Y]; positivity)
  change -max (|X| + |Y| / 2) (|X| / 2+|Y|)/4  ≤  _ at hlin
  rw [hX,hY] at hlin
  rw [hrepr]
  nlinarith only [hlin,(abs_le.mp hterm).1,hquad,
    mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg f)) (sq_nonneg s)]

private theorem indicator_mono {a b : ℝ} (h : a ≤ b) :
    (if 0<a then (1:ℝ≥0∞) else 0)  ≤  (if 0<b then 1 else 0) := by
  by_cases ha : 0 < a
  · simp only [if_pos ha, if_pos (ha.trans_le h), le_refl]
  · simp only [if_neg ha, zero_le]

/-- Two opposite heights remove the unknown sign of the odd cubic coefficient. -/
theorem quintic_quarter_opposite_lower (α β f θ : ℝ) (hf : f∈Icc (0:ℝ) (1/4)) :
    quinticOppositeHeights |Real.sin (2*θ+α+β)| |Real.sin (5*θ+α)| |Real.cos (5*θ+α)|  ≤ 
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
  let c := Real.sin (2*θ+α+β)
  let y := Real.sin (5*θ+α)
  let k := Real.cos (5*θ+α)
  let F := fun h : ℝ => if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0
  change quinticOppositeHeights |c| |y| |k|  ≤  ∫⁻ h : ℝ, F h
  rw [←lintegral_Ioi_add_comp_neg F]
  have hh (t : ℝ) (ht : 0<t) :
      quinticQuarterTest |c| |y| (if 0 ≤ c*k then |k| else -|k|) t  ≤  cubicPhaseTest 5 α β f 1 θ t ∧
      quinticQuarterTest |c| |y| (if 0 ≤ c*k then -|k| else |k|) t  ≤  cubicPhaseTest 5 α β f 1 θ (-t) := by
    let G (v : ℝ) :=
      let A := 2 * |v| * |c| * |y|
      let B := 4 * v^4
      (|c| * |y|)^2 - |y| / 432 - max (A+B/2) (A/2+B)/4 - v^2/12 + 4*v^3*c*k - 4*v^6
    have p : G t  ≤  cubicPhaseTest 5 α β f 1 θ t := quarter_signed_lower α β f θ t hf
    have m : G (-t)  ≤  cubicPhaseTest 5 α β f 1 θ (-t) := quarter_signed_lower α β f θ (-t) hf
    dsimp only [G] at p m
    rw [abs_of_pos ht] at p
    rw [abs_neg,abs_of_pos ht,neg_sq,show (-t)^4=t^4 by ring,
      show (-t)^6=t^6 by ring,show (-t)^3= -t^3 by ring] at m
    have H := abs_mul c k
    unfold quinticQuarterTest
    by_cases hc : 0 ≤ c*k
    · simp only [if_pos hc]
      rw [abs_of_nonneg hc] at H
      constructor
      · nlinarith only [p,congrArg (fun z : ℝ => 4*t^3*z) H]
      · nlinarith only [m,congrArg (fun z : ℝ => 4*t^3*z) H]
    · simp only [if_neg hc]
      rw [abs_of_neg (lt_of_not_ge hc)] at H
      constructor
      · nlinarith only [p,congrArg (fun z : ℝ => 4*t^3*z) H]
      · nlinarith only [m,congrArg (fun z : ℝ => 4*t^3*z) H]
  unfold quinticOppositeHeights quinticQuarterHeight
  by_cases hc : 0 ≤ c*k
  · apply add_le_add <;> apply setLIntegral_mono' measurableSet_Ioi <;> intro t ht
    · exact indicator_mono (by simpa only [if_pos hc] using (hh t ht).1)
    · exact indicator_mono (by simpa only [if_pos hc] using (hh t ht).2)
  · rw [add_comm]
    apply add_le_add <;> apply setLIntegral_mono' measurableSet_Ioi <;> intro t ht
    · exact indicator_mono (by simpa only [if_neg hc] using (hh t ht).1)
    · exact indicator_mono (by simpa only [if_neg hc] using (hh t ht).2)

/-- Pairing directions separated by π/2 interchanges the two direction
coordinates. The unknown phase of the cubic coefficient enters only through r. -/
theorem quintic_quarter_four_heights (α β f : ℝ) (hf : f ∈ Icc (0 : ℝ) (1/4)) :
    (∫⁻ θ in Icc (0 : ℝ) (Real.pi/2),
      let r := |Real.sin (2*θ+α+β)|
      let y := |Real.sin (5*θ+α)|
      let x := |Real.cos (5*θ+α)|
      quinticOppositeHeights r y x + quinticOppositeHeights r x y)  ≤ 
      quinticPhaseArea α β f 1 := by
  let F := fun θ : ℝ => ∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1 : ℝ≥0∞) else 0
  have hm : Measurable F := by
    have hc : Continuous (fun v : ℝ × ℝ => cubicPhaseTest 5 α β f 1 v.1 v.2) := by
      unfold cubicPhaseTest
      fun_prop
    exact (Measurable.ite (isOpen_lt continuous_const hc).measurableSet
      (measurable_const (a := (1 : ℝ≥0∞))) (measurable_const (a := (0 : ℝ≥0∞)))).lintegral_prod_right
  calc
    _  ≤  ∫⁻ θ in Icc (0 : ℝ) (Real.pi/2), F θ + F (θ+Real.pi/2) := by
      apply lintegral_mono
      intro θ
      apply add_le_add (quintic_quarter_opposite_lower α β f θ hf)
      have hh := quintic_quarter_opposite_lower α β f (θ+Real.pi/2) hf
      rwa [show 2*(θ+Real.pi/2)+α+β=(2*θ+α+β)+Real.pi by ring, Real.sin_add_pi,abs_neg,
        show 5*(θ+Real.pi/2)+α=(5*θ+α+Real.pi/2)+2*Real.pi by ring,
        Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_add_pi_div_two,
        Real.cos_add_pi_div_two,abs_neg] at hh
    _ = _ := by
      rw [lintegral_add_left hm, ←lintegral_Icc_double _ (Real.pi/2) (by positivity),
        show 2*(Real.pi/2)=Real.pi by ring]
      rfl

end EHP

noncomputable section
open Set
namespace EHP.Certificates.QuinticQuarter

open QuinticPaired (Band)

def height (k : ℕ) : ℝ := k / 512

private def branch (pos first : Bool) (r₀ r₁ y₀ y₁ x₀ x₁ l u : ℝ) : ℝ :=
  let A := 2*u*r₁*y₁
  let B := 4*u^4
  (r₀*y₀)^2 - y₁/432 - (if first then A+B/2 else A/2+B)/4 - u^2/12 +
    (if pos then 4*r₀*x₀*l^3 else -(4*r₁*x₁*u^3)) - 4*u^6

private theorem score_cast (r y x : IntSpan) (pos first : Bool) (w : Band) :
    ((score r y x pos first w : ℤ) : ℝ) =
    432*65536^6*branch pos first ((r.lo:ℝ)/65536) ((r.hi:ℝ)/65536)
      ((y.lo:ℝ)/65536) ((y.hi:ℝ)/65536) ((x.lo:ℝ)/65536) ((x.hi:ℝ)/65536)
      (height w.lo) (height w.hi) := by
  cases pos <;> cases first <;> simp [score,branch,height] <;> ring

private theorem branch_pos (r y x : IntSpan) (pos first : Bool) (w : Band)
    (hc : 0 < score r y x pos first w) :
    0 < branch pos first ((r.lo:ℝ)/65536) ((r.hi:ℝ)/65536)
      ((y.lo:ℝ)/65536) ((y.hi:ℝ)/65536) ((x.lo:ℝ)/65536) ((x.hi:ℝ)/65536)
      (height w.lo) (height w.hi) := by
  have h : 0 < ((score r y x pos first w : ℤ) : ℝ) := by exact_mod_cast hc
  rw [score_cast] at h
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<432*65536^6)).mp h

private theorem branch_mono (pos first : Bool) (r₀ r r₁ y₀ y y₁ x₀ x x₁ l h u : ℝ)
    (hr : r ∈ Icc r₀ r₁) (hy : y ∈ Icc y₀ y₁) (hx : x ∈ Icc x₀ x₁) (hh : h ∈ Icc l u)
    (hr₀ : 0  ≤  r₀) (hy₀ : 0  ≤  y₀) (hx₀ : 0  ≤  x₀) (hl : 0  ≤  l) :
    branch pos first r₀ r₁ y₀ y₁ x₀ x₁ l u  ≤  branch pos first r r y y x x h h := by
  have hr' := hr₀.trans hr.1
  have hy' := hy₀.trans hy.1
  have hx' := hx₀.trans hx.1
  have hh' := hl.trans hh.1
  have hr₁ := hr'.trans hr.2
  have hy₁ := hy'.trans hy.2
  have hx₁ := hx'.trans hx.2
  have hu := hh'.trans hh.2
  have hbase : (r₀*y₀)^2  ≤  (r*y)^2 := by gcongr <;> first | positivity | exact hr.1 | exact hy.1
  have hA : 2*h*r*y  ≤  2*u*r₁*y₁ := by gcongr <;> first | positivity | exact hh.2 | exact hr.2 | exact hy.2
  have hB : h^4  ≤  u^4 := pow_le_pow_left₀ hh' hh.2 _
  have h₂ : h^2  ≤  u^2 := pow_le_pow_left₀ hh' hh.2 _
  have h₆ : h^6  ≤  u^6 := pow_le_pow_left₀ hh' hh.2 _
  have hpos : 4*r₀*x₀*l^3  ≤  4*r*x*h^3 := by gcongr <;> first | positivity | exact hr.1 | exact hx.1 | exact hh.1
  have hneg : 4*r*x*h^3  ≤  4*r₁*x₁*u^3 := by gcongr <;> first | positivity | exact hr.2 | exact hx.2 | exact hh.2
  cases pos <;> cases first <;> simp only [branch,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [hbase,hy.2,hA,hB,h₂,h₆,hpos,hneg]

private theorem normalized_mem {s : IntSpan} {v : ℝ} (hs : s.Contains (65536*v)) :
    v ∈ Icc ((s.lo:ℝ)/65536) ((s.hi:ℝ)/65536) := by
  constructor <;> linarith only [hs.1,hs.2]

/-- An accepted integer band is contained in the region where the continuous
test is strictly positive, including both endpoints. -/
theorem band_positive (sr sy sx : IntSpan) (pos : Bool) (w : Band)
    (h₁ : 0 < score sr sy sx pos true w) (h₂ : 0 < score sr sy sx pos false w)
    (r y x h : ℝ) (hr : sr.Contains (65536*r)) (hy : sy.Contains (65536*y))
    (hx : sx.Contains (65536*x)) (hh : h ∈ Icc (height w.lo) (height w.hi))
    (hr₀ : 0  ≤  sr.lo) (hy₀ : 0  ≤  sy.lo) (hx₀ : 0  ≤  sx.lo) :
    0 < quinticQuarterTest r y (if pos then x else -x) h := by
  have H (first : Bool) (hc : 0 < score sr sy sx pos first w) :
      0 < branch pos first r r y y x x h h :=
    (branch_pos sr sy sx pos first w hc).trans_le
      (branch_mono pos first _ _ _ _ _ _ _ _ _ _ _ _ (normalized_mem hr) (normalized_mem hy)
        (normalized_mem hx) hh (by positivity) (by positivity) (by positivity) (by unfold height; positivity))
  let A := 2*h*r*y
  let B := 4*h^4
  change 0 < (r*y)^2-y/432-max (A+B/2) (A/2+B)/4-h^2/12+
    4*r*(if pos then x else -x)*h^3-4*h^6
  rcases le_total (A+B/2) (A/2+B) with hab|hab
  · rw [max_eq_right hab]
    have hc := H false h₂
    cases pos <;> simp only [branch,A,B,Bool.false_eq_true,ite_false,ite_true] at hc ⊢ <;> linarith only [hc]
  · rw [max_eq_left hab]
    have hc := H true h₁
    cases pos <;> simp only [branch,A,B,Bool.false_eq_true,ite_false,ite_true] at hc ⊢ <;> linarith only [hc]

end EHP.Certificates.QuinticQuarter

noncomputable section
open Set
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band)
open QuinticQuarter (height)

/-- The integer sextic is a lower bound on the entire coefficient box for
every nonnegative height. Both signs of the radial coordinate are allowed. -/
theorem poly_lower {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) (hh : 0  ≤  h) :
    (poly Y X S K R).value (512*h)  ≤ 
      512^6*(27*65536^7)*quinticCartesianTest y x s k r h := by
  let J := (Y.mul K).sub (X.mul S)
  let j := y*k-x*s
  have hj : J.Contains (65536^2*j) := by
    have e : (65536:ℝ)^2*j = (65536*y)*(65536*k)-(65536*x)*(65536*s) := by
      dsimp only [j]; ring
    rw [e]
    exact IntSpan.sub_mem (IntSpan.mul_mem hy hk) (IntSpan.mul_mem hx hs)
  let A : ℤ := 27*65536^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let B : ℤ := 54*65536^4*((R.mul Y).mul S).lo
  let C : ℤ := 27*65536^5*S.square.lo-36*65536^3*J.square.hi
  let D : ℤ := 108*65536^5*(R.mul X).lo
  let E : ℤ := 108*65536^6*K.lo
  have ha : (A:ℝ)  ≤  27*65536^7*((r*y)^2+4/27*y*j^3) := by
    dsimp only [A]
    push_cast
    linarith only [(IntSpan.square_mem (IntSpan.mul_mem hr hy)).1,
      (IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hb : (B:ℝ)  ≤  27*65536^7*(2*r*y*s) := by
    dsimp only [B]; push_cast
    linarith only [(IntSpan.mul_mem (IntSpan.mul_mem hr hy) hs).1]
  have hc : (C:ℝ)  ≤  27*65536^7*(s^2-4/3*j^2) := by
    dsimp only [C]; push_cast
    linarith only [(IntSpan.square_mem hs).1,(IntSpan.square_mem hj).2]
  have hd : (D:ℝ)  ≤  27*65536^7*(4*r*x) := by
    dsimp only [D]; push_cast
    linarith only [(IntSpan.mul_mem hr hx).1]
  have he : (E:ℝ)  ≤  27*65536^7*(4*k) := by
    dsimp only [E]; push_cast
    linarith only [hk.1]
  change (HeightSextic.mk (A*512^6) (B*512^5) (C*512^4) (D*512^3)
    (E*512^2) (-108*65536^7)).value _  ≤  _
  dsimp only [HeightSextic.value,quinticCartesianTest]
  change _  ≤  512^6*(27*65536^7)*((r*y)^2+4/27*y*j^3 + h^2*(s^2-4/3*j^2) +
    4*k*h^4 - 4*h^6 + r*(2*h*y*s+4*h^3*x))
  push_cast
  linarith only [ha, mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right hd (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right he (pow_nonneg hh 4)]

theorem band_positive {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) {w : Band} (hw : w.lo < w.hi)
    (hc : (poly Y X S K R).positive w = true)
    (hh : h ∈ Icc (height w.lo) (height w.hi)) :
    0 < quinticCartesianTest y x s k r h := by
  have hl : (w.lo:ℝ)/512  ≤  h := hh.1
  have hu : h  ≤  (w.hi:ℝ)/512 := hh.2
  have ht : 512*h ∈ Icc (w.lo:ℝ) w.hi :=
    ⟨by linarith only [hl],by linarith only [hu]⟩
  have hpos := (HeightSextic.positive_sound hw hc ht).trans_le
    (poly_lower hy hx hs hk hr (le_trans (by positivity) hl))
  exact pos_of_mul_pos_right hpos (by norm_num)

end EHP.Certificates.QuinticHalf

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band bandUnits)
open QuinticQuarter (height)

private def channel (y x s k r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ), if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0

private theorem width_channels (y x s k r : ℝ) :
    quinticCartesianWidth y x s k r = channel y x s k r + channel y x s k (-r) := by
  have hn (h : ℝ) : quinticCartesianTest y x s k r (-h) =
      quinticCartesianTest y x s k (-r) h := by unfold quinticCartesianTest; ring
  have hcont : Continuous (fun h => quinticCartesianTest y x s k r h) := by
    unfold quinticCartesianTest; fun_prop
  unfold quinticCartesianWidth channel
  simp only [hn]
  apply lintegral_add_left
  exact Measurable.ite (measurableSet_lt measurable_const hcont.measurable) measurable_const measurable_const

private theorem height_mono : Monotone height := by
  intro i j h; unfold height; gcongr

private theorem height_mass_add (a b : ℕ) :
    ENNReal.ofReal (height (a+b)) = ENNReal.ofReal (height a) + ENNReal.ofReal (height b) := by
  rw [show height (a+b)=height a+height b by simp only [height,Nat.cast_add,add_div],
    ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity)]

private theorem bands_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    (ws : List Band) (prev : ℕ) (hc : bandCheck (poly Y X S K R) prev ws = true) :
    ENNReal.ofReal (height (bandUnits ws))  ≤  ∫⁻ h in Ioi (height prev),
      if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0 := by
  induction ws generalizing prev with
  | nil => simp [bandUnits,height]
  | cons w tail ih =>
    have ok : (prev  ≤  w.lo ∧ w.lo < w.hi) ∧ (poly Y X S K R).positive w = true ∧
        bandCheck (poly Y X S K R) w.hi tail = true := by
      simpa only [bandCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    obtain ⟨⟨hp,hw⟩,hpos,hnext⟩ := ok
    let G := fun h : ℝ => if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0
    have here : ENNReal.ofReal (height w.hi - height w.lo)  ≤  ∫⁻ h in Ioc (height w.lo) (height w.hi), G h := by
      rw [←Real.volume_Ioc]
      calc
        _ = ∫⁻ h in Ioc (height w.lo) (height w.hi), (1:ℝ≥0∞) := by simp
        _  ≤  _ := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro h hh
          simp only [G,if_pos (band_positive hy hx hs hk hr hw hpos (Ioc_subset_Icc_self hh)),le_refl]
    change ENNReal.ofReal (height ((w.hi-w.lo)+bandUnits tail))  ≤  ∫⁻ h in Ioi (height prev), G h
    rw [height_mass_add,show height (w.hi-w.lo) = height w.hi-height w.lo by
      simp only [height,Nat.cast_sub hw.le,sub_div] ]
    have H := add_le_add here (ih w.hi hnext)
    change _  ≤  (∫⁻ h in Ioc (height w.lo) (height w.hi), G h) + (∫⁻ h in Ioi (height w.hi), G h) at H
    rw [←lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      Ioc_union_Ioi_eq_Ioi (height_mono hw.le)] at H
    exact H.trans (lintegral_mono_set (fun h hh => (height_mono hp).trans_lt hh))

private theorem channel_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    {ws : List Band} (hc : bandCheck (poly Y X S K R) 0 ws = true) :
    ENNReal.ofReal (height (bandUnits ws))  ≤  channel y x s k r := by
  simpa only [channel,show height 0 = 0 by norm_num [height] ] using bands_lower hy hx hs hk hr ws 0 hc

/-- Four disjoint lists of height intervals give a lower bound for the sum
of the two widths. The Cartesian and radial enclosures may be arbitrary. -/
theorem four_channel_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (v : Witness) (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    (h₁ : bandCheck (poly Y X S K R) 0 v.firstPos = true)
    (h₂ : bandCheck (poly Y X S K R.neg) 0 v.firstNeg = true)
    (h₃ : bandCheck (poly X Y S K.neg R) 0 v.secondPos = true)
    (h₄ : bandCheck (poly X Y S K.neg R.neg) 0 v.secondNeg = true) :
    ENNReal.ofReal (height v.units)  ≤  quinticCartesianWidth y x s k r +
      quinticCartesianWidth x y s (-k) r := by
  have hnr : R.neg.Contains (65536*(-r)) := by simpa only [mul_neg] using IntSpan.neg_mem hr
  have hnk : K.neg.Contains (65536*(-k)) := by simpa only [mul_neg] using IntSpan.neg_mem hk
  have H := add_le_add
    (add_le_add (channel_lower hy hx hs hk hr h₁) (channel_lower hy hx hs hk hnr h₂))
    (add_le_add (channel_lower hx hy hs hnk hr h₃) (channel_lower hx hy hs hnk hnr h₄))
  simpa only [Witness.units,height_mass_add,width_channels] using H

theorem leaf_lower {i q : ℕ} {b : Box} {v : Witness} (hc : leafCheck i q b v = true)
    {y x s k r : ℝ}
    (hy : (arcSpan b.yl b.yu).Contains (65536*y))
    (hx : (arcSpan (64-b.yu) (64-b.yl)).Contains (65536*x))
    (hs : (coordSpan b.sl b.su).Contains (65536*s))
    (hk : (coordSpan b.kl b.ku).Contains (65536*k))
    (hr : (QuinticQuarter.cell i).Contains (65536*r)) :
    ENNReal.ofReal (height q)  ≤  quinticCartesianWidth y x s k r + quinticCartesianWidth x y s (-k) r := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  obtain ⟨_,_,hq,h₁,h₂,h₃,h₄⟩ := hc
  exact (ENNReal.ofReal_le_ofReal (height_mono hq)).trans
    (four_channel_lower v hy hx hs hk hr h₁ h₂ h₃ h₄)

end EHP.Certificates.QuinticHalf

noncomputable section
open Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticQuarter (height edge edge_zero edge_quadrant endpoint_approx)

def coord (i : ℕ) : ℝ := (grid i:ℝ)/65536

def Box.Contains (b : Box) (t s k : ℝ) : Prop :=
  t ∈ Icc (edge b.yl) (edge b.yu) ∧ s ∈ Icc (coord b.sl) (coord b.su) ∧
  k ∈ Icc (coord b.kl) (coord b.ku)

private theorem coord_contains {l u : ℕ} {s : ℝ} (h : s ∈ Icc (coord l) (coord u)) :
    (coordSpan l u).Contains (65536*s) := by
  obtain ⟨h₀,h₁⟩ := h
  dsimp only [coord] at h₀ h₁
  exact ⟨by dsimp [coordSpan]; linarith only [h₀],by dsimp [coordSpan]; linarith only [h₁]⟩

private theorem arc_contains (l u : ℕ) (hlu : l ≤ u) (hu : u ≤ 64) (t : ℝ)
    (ht : t∈Icc (edge l) (edge u)) : (arcSpan l u).Contains (65536*Real.sin t) := by
  have h0 := (edge_quadrant l (hlu.trans hu)).1
  have h1 := (edge_quadrant u hu).2
  have ht0 := h0.trans ht.1
  have ht1 := ht.2.trans h1
  have hb₀ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0,Real.pi_pos]) ht1 ht.1
  have hb₁ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht0,Real.pi_pos]) h1 ht.2
  have hsin := Real.sin_nonneg_of_mem_Icc ⟨ht0,by linarith only [ht1,Real.pi_pos]⟩
  have hl := (abs_le.mp (endpoint_approx l (hlu.trans hu))).1
  have hh := (abs_le.mp (endpoint_approx u hu)).2
  simp only [arcSpan,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hsin],by linarith only [hl,hb₀]⟩,
    ⟨by linarith only [Real.sin_le_one t],by linarith only [hh,hb₁]⟩⟩

private theorem edge_complement (i : ℕ) (hi : i ≤ 64) : edge (64-i)=Real.pi/2-edge i := by
  simp only [edge,Nat.cast_sub hi,Nat.cast_ofNat]
  ring

theorem Tree.width_lower {i q : ℕ} (tree : Tree) {b : Box} (ok : tree.check i q b=true)
    {t s k r : ℝ} (point : b.Contains t s k) (hr : (QuinticQuarter.cell i).Contains (65536*r)) :
    ENNReal.ofReal (height q)  ≤  quinticCartesianWidth (Real.sin t) (Real.cos t) s k r +
      quinticCartesianWidth (Real.cos t) (Real.sin t) s (-k) r := by
  induction tree generalizing b with
  | leaf v =>
    change leafCheck i q b v=true at ok
    have bounds := ok
    simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at bounds
    have hlo : b.yl ≤ b.yu := bounds.1
    have hup : b.yu ≤ 64 := by have := bounds.2.1; omega
    obtain ⟨ht,hs,hk⟩ := point
    apply leaf_lower ok (arc_contains _ _ hlo hup t ht) _ (coord_contains hs) (coord_contains hk) hr
    rw [←Real.sin_pi_div_two_sub t]
    apply arc_contains _ _ (by omega) (by omega)
    rw [edge_complement _ hup,edge_complement _ (hlo.trans hup)]
    exact ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
  | angle m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total t (edge m) with hm|hm
    · exact ih₀ ok.1 ⟨⟨ht.1,hm⟩,hs,hk⟩
    · exact ih₁ ok.2 ⟨⟨hm,ht.2⟩,hs,hk⟩
  | imagPart m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total s (coord m) with hm|hm
    · exact ih₀ ok.1 ⟨ht,⟨hs.1,hm⟩,hk⟩
    · exact ih₁ ok.2 ⟨ht,⟨hm,hs.2⟩,hk⟩
  | realPart m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total k (coord m) with hm|hm
    · exact ih₀ ok.1 ⟨ht,hs,⟨hk.1,hm⟩⟩
    · exact ih₁ ok.2 ⟨ht,hs,⟨hm,hk.2⟩⟩

private theorem root_contains {t s k : ℝ} (ht : t ∈ Icc (0:ℝ) (Real.pi/4))
    (hs : |s| ≤ 1/2) (hk : |k| ≤ 1/2) : root.Contains t s k := by
  have e : edge 32=Real.pi/4 := by unfold edge; norm_num; ring
  simpa only [root,Box.Contains,Set.mem_Icc,edge_zero,e,show coord 0 = -(1/2:ℝ) by norm_num [coord,grid],
    show coord 32 = (1/2:ℝ) by norm_num [coord,grid] ] using
    And.intro ht (And.intro (abs_le.mp hs) (abs_le.mp hk))

/-- Fold any direction into the first octant. Interchanging its coordinates
reverses k in the certificate and preserves the coefficient square. -/
theorem Covered.paired_width {i q : ℕ} (row : Covered i q root) (hi : i<64)
    (α θ f r : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hb : r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    ENNReal.ofReal (height q)  ≤  quinticPairedWidth α f θ r := by
  obtain ⟨tree,ok⟩ := row
  obtain ⟨s,k,H,he⟩ := quintic_paired_width_disk α f θ r
  obtain ⟨t,ht,ht'⟩ := QuinticQuarter.phase_octant (5*θ+α)
  have hs : |s| ≤ 1/2 := (le_trans ((sq_le_sq₀ (abs_nonneg s) hf.1).mp (by
    rw [sq_abs]; linarith only [H,sq_nonneg k])) hf.2)
  have hk : |k| ≤ 1/2 := (le_trans ((sq_le_sq₀ (abs_nonneg k) hf.1).mp (by
    rw [sq_abs]; linarith only [H,sq_nonneg s])) hf.2)
  have rad := QuinticQuarter.cell_contains i hi r hr hb
  rw [he]
  rcases ht' with ⟨hy,hx⟩ | ⟨hy,hx⟩
  · simpa only [hy,hx] using tree.width_lower ok (root_contains ht hs hk) rad
  · have hnk : |-k| ≤ 1/2 := by simpa only [abs_neg] using hk
    rw [add_comm]
    simpa only [hy,hx,neg_neg] using tree.width_lower ok (root_contains ht hs hnk) rad

end EHP.Certificates.QuinticHalf

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticQuarter (height)

/-- An integer minimum over each radial bin contributes its full angular
mass. This includes both angular endpoints and every second phase. -/
theorem area_from_rows (v : ℕ → ℕ) (rows : ∀ i < 64, Covered i (v i) root)
    (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) :
    ENNReal.ofReal (((∑ i ∈ Finset.range 64, v i : ℕ):ℝ)/512 * (Real.pi/128))  ≤ 
      quinticPhaseArea α β f 1 := by
  have heven (θ h : ℝ) : cubicEvenSlice 5 α f θ h =
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    unfold cubicEvenSlice
    norm_num
    ring
  let mass (i : ℕ) := ENNReal.ofReal (height (v i))
  have H := quintic_radial_weights_lower α β f (fun _ => 0) mass 0 measurable_const (by
    intro t _ i hi r hr hb
    simpa only [zero_add,add_zero,mass] using (rows i hi).paired_width hi α t f r hf hr hb)
  simp only [lintegral_zero,zero_add,zero_mul,add_zero] at H
  have he : (∑ i ∈ Finset.range 64, mass i) =
      ENNReal.ofReal (((∑ i ∈ Finset.range 64, v i : ℕ):ℝ)/512) := by
    simp only [mass,height,Nat.cast_sum]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),Finset.sum_div]
  rw [he,←ENNReal.ofReal_mul (by positivity)] at H
  exact H

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

def units : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 39
  | 4 => 109
  | 5 => 224
  | 6 => 284
  | 7 => 334
  | 8 => 369
  | 9 => 399
  | 10 => 429
  | 11 => 454
  | 12 => 474
  | 13 => 489
  | 14 => 514
  | 15 => 529
  | 16 => 579
  | 17 => 609
  | 18 => 644
  | 19 => 684
  | 20 => 739
  | 21 => 779
  | 22 => 804
  | 23 => 834
  | 24 => 854
  | 25 => 874
  | 26 => 894
  | 27 => 909
  | 28 => 929
  | 29 => 949
  | 30 => 959
  | 31 => 974
  | 32 => 989
  | 33 => 999
  | 34 => 1014
  | 35 => 1019
  | 36 => 1034
  | 37 => 1039
  | 38 => 1049
  | 39 => 1054
  | 40 => 1064
  | 41 => 1069
  | 42 => 1079
  | 43 => 1084
  | 44 => 1094
  | 45 => 1094
  | 46 => 1099
  | 47 => 1114
  | 48 => 1119
  | 49 => 1119
  | 50 => 1124
  | 51 => 1134
  | 52 => 1134
  | 53 => 1134
  | 54 => 1134
  | 55 => 1144
  | 56 => 1149
  | 57 => 1149
  | 58 => 1149
  | 59 => 1149
  | 60 => 1149
  | 61 => 1149
  | 62 => 1149
  | 63 => 1149
  | _ => 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem total_units : ∑ i ∈ Finset.range 64, units i = 52789 := by
  decide +kernel

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

set_option maxRecDepth 60000 in
def tree020 : Tree :=
(.angle 16
(.imagPart 16
(.angle 8
(.imagPart 8
(.realPart 16
(.imagPart 4
(.realPart 8
(.angle 4
(.imagPart 2
(.angle 2
(.leaf ⟨[⟨94,256⟩],[],[⟨0,211⟩],[⟨0,383⟩]⟩)
(.leaf ⟨[⟨119,247⟩],[⟨0,47⟩],[⟨0,211⟩],[⟨0,375⟩]⟩))
(.angle 2
(.leaf ⟨[⟨82,264⟩],[],[⟨0,225⟩],[⟨0,374⟩]⟩)
(.leaf ⟨[⟨104,257⟩],[],[⟨0,226⟩],[⟨0,366⟩]⟩)))
(.imagPart 2
(.angle 6
(.leaf ⟨[⟨139,237⟩],[⟨0,72⟩],[⟨0,210⟩],[⟨0,367⟩]⟩)
(.leaf ⟨[⟨0,29⟩,⟨157,224⟩],[⟨0,92⟩],[⟨0,209⟩],[⟨0,358⟩]⟩))
(.angle 6
(.leaf ⟨[⟨118,250⟩],[⟨0,69⟩],[⟨0,226⟩],[⟨0,358⟩]⟩)
(.leaf ⟨[⟨129,243⟩],[⟨0,88⟩],[⟨0,227⟩],[⟨0,349⟩]⟩))))
(.angle 4
(.angle 2
(.leaf ⟨[⟨99,310⟩],[],[⟨0,214⟩],[⟨0,356⟩]⟩)
(.leaf ⟨[⟨123,302⟩],[],[⟨0,216⟩],[⟨0,350⟩]⟩))
(.imagPart 2
(.leaf ⟨[⟨152,293⟩],[⟨0,71⟩],[⟨0,218⟩],[⟨0,346⟩]⟩)
(.leaf ⟨[⟨134,304⟩],[],[⟨0,232⟩],[⟨0,337⟩]⟩))))
(.realPart 8
(.angle 4
(.angle 2
(.leaf ⟨[⟨80,263⟩],[],[⟨0,234⟩],[⟨0,354⟩]⟩)
(.leaf ⟨[⟨100,257⟩],[],[⟨0,236⟩],[⟨0,346⟩]⟩))
(.angle 6
(.leaf ⟨[⟨112,251⟩],[⟨0,60⟩],[⟨0,237⟩],[⟨0,337⟩]⟩)
(.leaf ⟨[⟨118,245⟩],[⟨0,78⟩],[⟨0,239⟩],[⟨0,329⟩]⟩)))
(.angle 4
(.leaf ⟨[⟨98,318⟩],[],[⟨0,236⟩],[⟨0,332⟩]⟩)
(.leaf ⟨[⟨126,305⟩],[⟨0,59⟩],[⟨0,240⟩],[⟨0,319⟩]⟩))))
(.realPart 24
(.imagPart 4
(.angle 4
(.leaf ⟨[⟨121,366⟩],[],[⟨0,197⟩],[⟨0,323⟩]⟩)
(.leaf ⟨[⟨160,349⟩],[⟨0,60⟩],[⟨0,204⟩],[⟨0,316⟩]⟩))
(.leaf ⟨[⟨132,365⟩],[],[⟨0,214⟩],[⟨0,296⟩]⟩))
(.angle 4
(.imagPart 4
(.leaf ⟨[⟨118,427⟩],[],[⟨0,163⟩],[⟨0,283⟩]⟩)
(.leaf ⟨[⟨95,435⟩],[],[⟨0,179⟩],[⟨0,265⟩]⟩))
(.imagPart 4
(.leaf ⟨[⟨155,413⟩],[⟨0,57⟩],[⟨0,168⟩],[⟨0,279⟩]⟩)
(.leaf ⟨[⟨124,425⟩],[],[⟨0,185⟩],[⟨0,260⟩]⟩)))))
(.realPart 16
(.realPart 8
(.angle 4
(.leaf ⟨[⟨80,268⟩],[],[⟨0,260⟩],[⟨0,304⟩]⟩)
(.leaf ⟨[⟨95,260⟩],[⟨0,45⟩],[⟨0,266⟩],[⟨0,286⟩]⟩))
(.leaf ⟨[⟨103,319⟩],[],[⟨0,255⟩],[⟨0,282⟩]⟩))
(.realPart 24
(.leaf ⟨[⟨102,377⟩],[],[⟨0,234⟩],[⟨0,261⟩]⟩)
(.leaf ⟨[⟨103,434⟩],[],[⟨0,194⟩],[⟨0,223⟩]⟩))))
(.imagPart 8
(.realPart 16
(.angle 12
(.realPart 8
(.imagPart 4
(.realPart 4
(.imagPart 2
(.angle 10
(.leaf ⟨[⟨155,226⟩],[⟨0,111⟩],[⟨0,235⟩],[⟨0,371⟩]⟩)
(.leaf ⟨[⟨0,56⟩],[⟨0,127⟩],[⟨0,235⟩],[⟨0,362⟩]⟩))
(.leaf ⟨[⟨167,217⟩],[⟨0,107⟩],[⟨0,244⟩],[⟨0,352⟩]⟩))
(.angle 10
(.leaf ⟨[⟨174,240⟩],[⟨0,102⟩],[⟨0,231⟩],[⟨0,353⟩]⟩)
(.leaf ⟨[⟨0,51⟩],[⟨0,117⟩],[⟨0,232⟩],[⟨0,345⟩]⟩)))
(.angle 10
(.leaf ⟨[⟨118,239⟩],[⟨0,94⟩],[⟨0,240⟩],[⟨0,320⟩]⟩)
(.leaf ⟨[⟨104,234⟩],[⟨0,108⟩],[⟨0,242⟩],[⟨0,311⟩]⟩)))
(.imagPart 4
(.imagPart 2
(.leaf ⟨[⟨185,269⟩],[⟨0,108⟩],[⟨0,218⟩],[⟨0,332⟩]⟩)
(.leaf ⟨[⟨155,287⟩],[⟨0,105⟩],[⟨0,233⟩],[⟨0,323⟩]⟩))
(.leaf ⟨[⟨140,292⟩],[⟨0,93⟩],[⟨0,243⟩],[⟨0,305⟩]⟩)))
(.imagPart 4
(.realPart 8
(.realPart 4
(.angle 14
(.leaf ⟨[⟨0,66⟩],[⟨0,132⟩],[⟨0,220⟩],[⟨0,340⟩]⟩)
(.leaf ⟨[⟨0,84⟩],[⟨0,145⟩],[⟨0,218⟩],[⟨0,330⟩]⟩))
(.angle 14
(.leaf ⟨[⟨0,65⟩],[⟨0,132⟩],[⟨0,232⟩],[⟨0,336⟩]⟩)
(.leaf ⟨[⟨0,82⟩],[⟨0,145⟩],[⟨0,231⟩],[⟨0,326⟩]⟩)))
(.realPart 12
(.angle 14
(.leaf ⟨[⟨177,263⟩],[⟨0,132⟩],[⟨0,237⟩],[⟨0,330⟩]⟩)
(.leaf ⟨[⟨0,79⟩],[⟨0,145⟩],[⟨0,238⟩],[⟨0,321⟩]⟩))
(.leaf ⟨[⟨204,281⟩],[⟨0,131⟩],[⟨0,227⟩],[⟨0,315⟩]⟩)))
(.realPart 8
(.leaf ⟨[⟨0,88⟩,⟨155,194⟩],[⟨0,121⟩],[⟨0,230⟩],[⟨0,291⟩]⟩)
(.leaf ⟨[⟨138,277⟩],[⟨0,121⟩],[⟨0,246⟩],[⟨0,290⟩]⟩))))
(.realPart 24
(.imagPart 4
(.angle 12
(.leaf ⟨[⟨191,328⟩],[⟨0,95⟩],[⟨0,209⟩],[⟨0,307⟩]⟩)
(.leaf ⟨[⟨0,52⟩,⟨229,294⟩],[⟨0,124⟩],[⟨0,211⟩],[⟨0,296⟩]⟩))
(.leaf ⟨[⟨0,30⟩,⟨182,332⟩],[⟨0,88⟩],[⟨0,222⟩],[⟨0,277⟩]⟩))
(.imagPart 4
(.angle 12
(.leaf ⟨[⟨185,395⟩],[⟨0,91⟩],[⟨0,173⟩],[⟨0,274⟩]⟩)
(.leaf ⟨[⟨0,51⟩,⟨215,372⟩],[⟨0,118⟩],[⟨0,178⟩],[⟨0,268⟩]⟩))
(.leaf ⟨[⟨0,29⟩,⟨182,394⟩],[⟨0,82⟩],[⟨0,181⟩],[⟨0,245⟩]⟩))))
(.realPart 16
(.angle 12
(.leaf ⟨[⟨0,52⟩,⟨104,245⟩],[⟨0,72⟩],[⟨0,235⟩],[⟨0,243⟩]⟩)
(.leaf ⟨[⟨0,236⟩],[⟨0,96⟩],[⟨0,237⟩],[⟨0,229⟩]⟩))
(.angle 12
(.leaf ⟨[⟨101,360⟩],[⟨0,69⟩],[⟨0,202⟩],[⟨0,216⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨104,345⟩],[],[⟨0,203⟩],[⟨0,208⟩]⟩)))))
(.realPart 16
(.imagPart 24
(.angle 8
(.realPart 8
(.leaf ⟨[⟨73,258⟩],[],[⟨0,319⟩],[⟨0,235⟩]⟩)
(.leaf ⟨[⟨55,325⟩],[],[⟨0,306⟩],[⟨0,238⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,223⟩],[],[⟨0,342⟩],[⟨0,206⟩]⟩)
(.leaf ⟨[⟨0,312⟩],[],[⟨0,322⟩],[⟨0,212⟩]⟩)))
(.realPart 8
(.angle 8
(.imagPart 28
(.angle 4
(.leaf ⟨[⟨75,257⟩],[],[⟨0,362⟩],[⟨0,224⟩]⟩)
(.leaf ⟨[⟨30,252⟩],[],[⟨0,375⟩],[⟨0,214⟩]⟩))
(.angle 4
(.imagPart 30
(.leaf ⟨[⟨81,257⟩],[],[⟨0,381⟩],[⟨0,215⟩]⟩)
(.leaf ⟨[⟨97,247⟩],[],[⟨0,390⟩],[⟨0,203⟩]⟩))
(.angle 6
(.leaf ⟨[⟨45,243⟩],[],[⟨0,394⟩],[⟨0,197⟩]⟩)
(.leaf ⟨[⟨15,243⟩],[],[⟨0,400⟩],[⟨0,194⟩]⟩))))
(.imagPart 28
(.leaf ⟨[⟨23,215⟩],[],[⟨0,384⟩],[⟨0,188⟩]⟩)
(.angle 12
(.leaf ⟨[⟨25,225⟩],[],[⟨0,405⟩],[⟨0,183⟩]⟩)
(.leaf ⟨[⟨0,228⟩],[],[⟨0,416⟩],[⟨0,175⟩]⟩))))
(.angle 8
(.imagPart 28
(.leaf ⟨[⟨81,315⟩],[],[⟨0,342⟩],[⟨0,217⟩]⟩)
(.angle 4
(.leaf ⟨[⟨90,309⟩],[],[⟨0,361⟩],[⟨0,206⟩]⟩)
(.leaf ⟨[⟨51,311⟩],[],[⟨0,370⟩],[⟨0,197⟩]⟩)))
(.angle 12
(.leaf ⟨[⟨0,292⟩],[],[⟨0,361⟩],[⟨0,181⟩]⟩)
(.leaf ⟨[⟨0,294⟩],[],[⟨0,368⟩],[⟨0,170⟩]⟩)))))
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨51,379⟩],[],[⟨0,262⟩],[⟨0,191⟩]⟩)
(.leaf ⟨[⟨50,437⟩],[],[⟨0,211⟩],[⟨0,154⟩]⟩))
(.angle 8
(.realPart 24
(.leaf ⟨[⟨102,365⟩],[],[⟨0,306⟩],[⟨0,170⟩]⟩)
(.imagPart 28
(.leaf ⟨[⟨61,441⟩],[],[⟨0,261⟩],[⟨0,159⟩]⟩)
(.leaf ⟨[⟨84,435⟩],[],[⟨0,276⟩],[⟨0,140⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,367⟩],[],[⟨0,307⟩],[⟨0,144⟩]⟩)
(.leaf ⟨[⟨0,433⟩],[],[⟨0,247⟩],[⟨0,111⟩]⟩))))))
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.realPart 8
(.realPart 4
(.leaf ⟨[⟨0,85⟩],[⟨0,157⟩],[⟨0,193⟩],[⟨0,306⟩]⟩)
(.leaf ⟨[⟨0,83⟩],[⟨0,158⟩],[⟨0,208⟩],[⟨0,306⟩]⟩))
(.realPart 12
(.leaf ⟨[⟨0,81⟩],[⟨0,158⟩],[⟨0,220⟩],[⟨0,303⟩]⟩)
(.leaf ⟨[⟨0,79⟩],[⟨0,158⟩],[⟨0,225⟩],[⟨0,299⟩]⟩)))
(.realPart 8
(.angle 22
(.leaf ⟨[⟨0,142⟩],[⟨0,176⟩],[⟨0,182⟩],[⟨0,280⟩]⟩)
(.leaf ⟨[⟨0,160⟩],[⟨0,187⟩],[⟨0,177⟩],[⟨0,270⟩]⟩))
(.leaf ⟨[⟨0,105⟩],[⟨0,177⟩],[⟨0,192⟩],[⟨0,272⟩]⟩)))
(.angle 20
(.realPart 8
(.leaf ⟨[⟨0,197⟩],[⟨0,144⟩],[⟨0,229⟩],[⟨0,272⟩]⟩)
(.leaf ⟨[⟨104,262⟩],[⟨0,145⟩],[⟨0,248⟩],[⟨0,274⟩]⟩))
(.leaf ⟨[⟨0,166⟩],[⟨0,159⟩],[⟨0,188⟩],[⟨0,233⟩]⟩)))
(.imagPart 4
(.angle 28
(.realPart 8
(.leaf ⟨[⟨0,148⟩],[⟨0,196⟩],[⟨0,152⟩],[⟨0,247⟩]⟩)
(.leaf ⟨[⟨0,136⟩],[⟨0,198⟩],[⟨0,179⟩],[⟨0,254⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,170⟩],[⟨0,214⟩],[⟨0,138⟩],[⟨0,227⟩]⟩)
(.leaf ⟨[⟨0,166⟩],[⟨0,217⟩],[⟨0,161⟩],[⟨0,235⟩]⟩)))
(.angle 28
(.leaf ⟨[⟨0,184⟩],[⟨0,177⟩],[⟨0,180⟩],[⟨0,217⟩]⟩)
(.leaf ⟨[⟨0,195⟩],[⟨0,194⟩],[⟨0,169⟩],[⟨0,201⟩]⟩))))
(.angle 24
(.angle 20
(.leaf ⟨[⟨0,231⟩],[⟨0,116⟩],[⟨0,239⟩],[⟨0,216⟩]⟩)
(.leaf ⟨[⟨0,221⟩],[⟨0,132⟩],[⟨0,241⟩],[⟨0,202⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,183⟩],[⟨0,143⟩],[⟨0,297⟩],[⟨0,180⟩]⟩)
(.leaf ⟨[⟨0,263⟩],[⟨0,159⟩],[⟨0,283⟩],[⟨0,191⟩]⟩))))
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.realPart 24
(.realPart 20
(.leaf ⟨[⟨0,77⟩],[⟨0,156⟩],[⟨0,224⟩],[⟨0,294⟩]⟩)
(.leaf ⟨[⟨214,331⟩],[⟨0,154⟩],[⟨0,217⟩],[⟨0,286⟩]⟩))
(.realPart 28
(.leaf ⟨[⟨215,365⟩],[⟨0,150⟩],[⟨0,200⟩],[⟨0,274⟩]⟩)
(.leaf ⟨[⟨217,397⟩],[⟨0,147⟩],[⟨0,181⟩],[⟨0,261⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,94⟩],[⟨0,172⟩],[⟨0,205⟩],[⟨0,268⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨238,338⟩],[⟨0,175⟩],[⟨0,203⟩],[⟨0,264⟩]⟩)
(.leaf ⟨[⟨0,94⟩,⟨240,371⟩],[⟨0,171⟩],[⟨0,184⟩],[⟨0,252⟩]⟩))))
(.realPart 24
(.angle 20
(.leaf ⟨[⟨156,322⟩],[⟨0,142⟩],[⟨0,240⟩],[⟨0,267⟩]⟩)
(.leaf ⟨[⟨0,208⟩],[⟨0,164⟩],[⟨0,241⟩],[⟨0,253⟩]⟩))
(.angle 20
(.leaf ⟨[⟨167,381⟩],[⟨0,136⟩],[⟨0,198⟩],[⟨0,240⟩]⟩)
(.leaf ⟨[⟨169,360⟩],[⟨0,157⟩],[⟨0,201⟩],[⟨0,232⟩]⟩))))
(.imagPart 4
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,117⟩],[⟨0,194⟩],[⟨0,198⟩],[⟨0,253⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨0,118⟩],[⟨0,198⟩],[⟨0,204⟩],[⟨0,252⟩]⟩)
(.leaf ⟨[⟨0,113⟩,⟨277,330⟩],[⟨0,194⟩],[⟨0,185⟩],[⟨0,242⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,140⟩],[⟨0,215⟩],[⟨0,185⟩],[⟨0,236⟩]⟩)
(.leaf ⟨[⟨0,122⟩],[⟨0,206⟩],[⟨0,183⟩],[⟨0,230⟩]⟩)))
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,283⟩],[],[⟨0,242⟩],[⟨0,238⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨208,332⟩],[⟨0,177⟩],[⟨0,205⟩],[⟨0,222⟩]⟩))
(.leaf ⟨[⟨0,154⟩],[⟨0,184⟩],[⟨0,203⟩],[⟨0,210⟩]⟩))))
(.angle 24
(.leaf ⟨[⟨0,131⟩,⟨158,286⟩],[⟨0,107⟩],[⟨0,193⟩],[⟨0,188⟩]⟩)
(.realPart 24
(.leaf ⟨[⟨0,303⟩],[],[⟨0,255⟩],[⟨0,190⟩]⟩)
(.leaf ⟨[⟨0,208⟩,⟨208,345⟩],[⟨0,146⟩],[⟨0,189⟩],[⟨0,167⟩]⟩)))))
(.realPart 16
(.imagPart 24
(.angle 24
(.realPart 8
(.leaf ⟨[⟨0,203⟩],[],[⟨0,365⟩],[⟨0,179⟩]⟩)
(.leaf ⟨[⟨0,300⟩],[],[⟨0,337⟩],[⟨0,185⟩]⟩))
(.leaf ⟨[⟨0,205⟩],[⟨0,85⟩],[⟨0,331⟩],[⟨0,142⟩]⟩))
(.angle 24
(.angle 20
(.imagPart 28
(.leaf ⟨[⟨0,246⟩],[],[⟨0,364⟩],[⟨0,172⟩]⟩)
(.leaf ⟨[⟨0,233⟩],[],[⟨0,383⟩],[⟨0,157⟩]⟩))
(.leaf ⟨[⟨0,198⟩],[⟨0,30⟩],[⟨0,372⟩],[⟨0,140⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,210⟩],[⟨0,42⟩],[⟨0,377⟩],[⟨0,128⟩]⟩)
(.leaf ⟨[⟨0,220⟩],[⟨0,54⟩],[⟨0,378⟩],[⟨0,114⟩]⟩))))
(.imagPart 24
(.angle 24
(.leaf ⟨[⟨0,369⟩],[⟨0,80⟩],[⟨0,219⟩],[⟨0,134⟩]⟩)
(.leaf ⟨[⟨0,351⟩],[⟨0,114⟩],[⟨0,212⟩],[⟨0,110⟩]⟩))
(.angle 24
(.realPart 24
(.leaf ⟨[⟨0,369⟩],[],[⟨0,304⟩],[⟨0,117⟩]⟩)
(.leaf ⟨[⟨0,434⟩],[],[⟨0,231⟩],[⟨0,83⟩]⟩))
(.realPart 24
(.leaf ⟨[⟨0,370⟩],[],[⟨0,298⟩],[⟨0,88⟩]⟩)
(.leaf ⟨[⟨0,433⟩],[⟨0,85⟩],[⟨0,208⟩],[⟨0,55⟩]⟩)))))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem row020 : Covered 20 739 root :=
  ⟨tree020,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

set_option maxRecDepth 60000 in
def tree021 : Tree :=
(.angle 16
(.imagPart 16
(.angle 8
(.imagPart 8
(.realPart 16
(.imagPart 4
(.realPart 8
(.angle 4
(.angle 2
(.imagPart 2
(.leaf ⟨[⟨92,266⟩],[],[⟨0,220⟩],[⟨0,387⟩]⟩)
(.leaf ⟨[⟨80,273⟩],[],[⟨0,233⟩],[⟨0,378⟩]⟩))
(.imagPart 2
(.leaf ⟨[⟨115,258⟩],[⟨0,48⟩],[⟨0,220⟩],[⟨0,379⟩]⟩)
(.leaf ⟨[⟨101,267⟩],[⟨0,46⟩],[⟨0,235⟩],[⟨0,370⟩]⟩)))
(.imagPart 2
(.angle 6
(.leaf ⟨[⟨133,249⟩],[⟨0,73⟩],[⟨0,220⟩],[⟨0,371⟩]⟩)
(.leaf ⟨[⟨0,31⟩,⟨148,239⟩],[⟨0,93⟩],[⟨0,220⟩],[⟨0,363⟩]⟩))
(.angle 6
(.leaf ⟨[⟨115,261⟩],[⟨0,70⟩],[⟨0,236⟩],[⟨0,362⟩]⟩)
(.leaf ⟨[⟨124,254⟩],[⟨0,89⟩],[⟨0,237⟩],[⟨0,353⟩]⟩))))
(.angle 4
(.angle 2
(.leaf ⟨[⟨96,319⟩],[],[⟨0,222⟩],[⟨0,360⟩]⟩)
(.leaf ⟨[⟨120,312⟩],[⟨0,41⟩],[⟨0,224⟩],[⟨0,354⟩]⟩))
(.angle 6
(.leaf ⟨[⟨138,303⟩],[⟨0,64⟩],[⟨0,225⟩],[⟨0,347⟩]⟩)
(.leaf ⟨[⟨153,294⟩],[⟨0,84⟩],[⟨0,226⟩],[⟨0,340⟩]⟩))))
(.realPart 8
(.angle 4
(.angle 2
(.leaf ⟨[⟨78,272⟩],[],[⟨0,242⟩],[⟨0,359⟩]⟩)
(.leaf ⟨[⟨97,267⟩],[⟨0,38⟩],[⟨0,245⟩],[⟨0,351⟩]⟩))
(.angle 6
(.leaf ⟨[⟨108,261⟩],[⟨0,60⟩],[⟨0,247⟩],[⟨0,342⟩]⟩)
(.leaf ⟨[⟨113,256⟩],[⟨0,79⟩],[⟨0,249⟩],[⟨0,333⟩]⟩)))
(.angle 4
(.leaf ⟨[⟨96,326⟩],[],[⟨0,243⟩],[⟨0,336⟩]⟩)
(.leaf ⟨[⟨124,314⟩],[⟨0,60⟩],[⟨0,248⟩],[⟨0,323⟩]⟩))))
(.realPart 24
(.imagPart 4
(.angle 4
(.leaf ⟨[⟨119,373⟩],[],[⟨0,204⟩],[⟨0,327⟩]⟩)
(.leaf ⟨[⟨156,358⟩],[⟨0,62⟩],[⟨0,211⟩],[⟨0,320⟩]⟩))
(.angle 4
(.leaf ⟨[⟨95,384⟩],[],[⟨0,224⟩],[⟨0,310⟩]⟩)
(.leaf ⟨[⟨122,374⟩],[],[⟨0,231⟩],[⟨0,302⟩]⟩)))
(.angle 4
(.imagPart 4
(.angle 2
(.leaf ⟨[⟨90,439⟩],[],[⟨0,171⟩],[⟨0,292⟩]⟩)
(.leaf ⟨[⟨113,433⟩],[],[⟨0,174⟩],[⟨0,290⟩]⟩))
(.leaf ⟨[⟨94,441⟩],[],[⟨0,186⟩],[⟨0,271⟩]⟩))
(.imagPart 4
(.leaf ⟨[⟨153,419⟩],[⟨0,59⟩],[⟨0,175⟩],[⟨0,284⟩]⟩)
(.leaf ⟨[⟨122,431⟩],[⟨0,55⟩],[⟨0,192⟩],[⟨0,265⟩]⟩)))))
(.realPart 16
(.realPart 8
(.angle 4
(.realPart 4
(.leaf ⟨[⟨79,277⟩],[],[⟨0,293⟩],[⟨0,333⟩]⟩)
(.leaf ⟨[⟨76,306⟩],[],[⟨0,289⟩],[⟨0,326⟩]⟩))
(.leaf ⟨[⟨92,269⟩],[⟨0,46⟩],[⟨0,275⟩],[⟨0,292⟩]⟩))
(.angle 4
(.leaf ⟨[⟨74,335⟩],[],[⟨0,266⟩],[⟨0,300⟩]⟩)
(.leaf ⟨[⟨88,327⟩],[],[⟨0,273⟩],[⟨0,287⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨101,383⟩],[],[⟨0,240⟩],[⟨0,266⟩]⟩)
(.angle 4
(.leaf ⟨[⟨73,447⟩],[],[⟨0,204⟩],[⟨0,236⟩]⟩)
(.leaf ⟨[⟨91,440⟩],[],[⟨0,206⟩],[⟨0,229⟩]⟩)))))
(.imagPart 8
(.realPart 16
(.angle 12
(.realPart 8
(.imagPart 4
(.imagPart 2
(.angle 10
(.leaf ⟨[⟨0,43⟩,⟨161,227⟩],[⟨0,110⟩],[⟨0,219⟩],[⟨0,354⟩]⟩)
(.leaf ⟨[⟨0,57⟩,⟨175,211⟩],[⟨0,125⟩],[⟨0,218⟩],[⟨0,345⟩]⟩))
(.angle 10
(.leaf ⟨[⟨127,248⟩],[⟨0,106⟩],[⟨0,238⟩],[⟨0,345⟩]⟩)
(.leaf ⟨[⟨124,241⟩],[⟨0,121⟩],[⟨0,239⟩],[⟨0,336⟩]⟩)))
(.leaf ⟨[⟨0,45⟩,⟨148,232⟩],[⟨0,95⟩],[⟨0,241⟩],[⟨0,315⟩]⟩))
(.imagPart 4
(.angle 10
(.leaf ⟨[⟨166,284⟩],[⟨0,101⟩],[⟨0,227⟩],[⟨0,333⟩]⟩)
(.leaf ⟨[⟨0,52⟩,⟨179,272⟩],[⟨0,116⟩],[⟨0,227⟩],[⟨0,326⟩]⟩))
(.leaf ⟨[⟨135,301⟩],[⟨0,95⟩],[⟨0,251⟩],[⟨0,309⟩]⟩)))
(.imagPart 4
(.realPart 8
(.realPart 4
(.angle 14
(.leaf ⟨[⟨0,71⟩],[⟨0,134⟩],[⟨0,234⟩],[⟨0,344⟩]⟩)
(.leaf ⟨[⟨0,93⟩],[⟨0,147⟩],[⟨0,234⟩],[⟨0,334⟩]⟩))
(.angle 14
(.leaf ⟨[⟨0,69⟩],[⟨0,134⟩],[⟨0,244⟩],[⟨0,339⟩]⟩)
(.leaf ⟨[⟨0,89⟩],[⟨0,147⟩],[⟨0,245⟩],[⟨0,330⟩]⟩)))
(.angle 14
(.leaf ⟨[⟨0,65⟩,⟨192,257⟩],[⟨0,130⟩],[⟨0,227⟩],[⟨0,318⟩]⟩)
(.leaf ⟨[⟨0,80⟩,⟨212,232⟩],[⟨0,143⟩],[⟨0,227⟩],[⟨0,311⟩]⟩)))
(.realPart 8
(.leaf ⟨[⟨0,110⟩,⟨116,218⟩],[⟨0,123⟩],[⟨0,243⟩],[⟨0,296⟩]⟩)
(.leaf ⟨[⟨124,288⟩],[⟨0,123⟩],[⟨0,255⟩],[⟨0,294⟩]⟩))))
(.realPart 24
(.imagPart 4
(.angle 12
(.leaf ⟨[⟨0,33⟩,⟨186,338⟩],[⟨0,97⟩],[⟨0,216⟩],[⟨0,311⟩]⟩)
(.leaf ⟨[⟨0,54⟩,⟨216,310⟩],[⟨0,126⟩],[⟨0,218⟩],[⟨0,300⟩]⟩))
(.leaf ⟨[⟨0,31⟩,⟨177,341⟩],[⟨0,90⟩],[⟨0,229⟩],[⟨0,281⟩]⟩))
(.imagPart 4
(.angle 12
(.leaf ⟨[⟨0,34⟩,⟨182,402⟩],[⟨0,93⟩],[⟨0,181⟩],[⟨0,278⟩]⟩)
(.leaf ⟨[⟨0,54⟩,⟨209,381⟩],[⟨0,120⟩],[⟨0,185⟩],[⟨0,272⟩]⟩))
(.angle 12
(.leaf ⟨[⟨140,419⟩],[⟨0,88⟩],[⟨0,197⟩],[⟨0,259⟩]⟩)
(.leaf ⟨[⟨151,405⟩],[⟨0,115⟩],[⟨0,201⟩],[⟨0,252⟩]⟩)))))
(.realPart 16
(.angle 12
(.leaf ⟨[⟨0,104⟩,⟨104,255⟩],[⟨0,74⟩],[⟨0,244⟩],[⟨0,249⟩]⟩)
(.leaf ⟨[⟨0,247⟩],[⟨0,98⟩],[⟨0,247⟩],[⟨0,235⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,70⟩,⟨91,367⟩],[⟨0,70⟩],[⟨0,209⟩],[⟨0,221⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨104,353⟩],[⟨0,93⟩],[⟨0,211⟩],[⟨0,213⟩]⟩)))))
(.realPart 16
(.imagPart 24
(.angle 8
(.realPart 8
(.angle 4
(.leaf ⟨[⟨48,279⟩],[],[⟨0,327⟩],[⟨0,258⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨104,269⟩],[],[⟨0,339⟩],[⟨0,243⟩]⟩))
(.leaf ⟨[⟨54,332⟩],[],[⟨0,311⟩],[⟨0,244⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,236⟩],[],[⟨0,347⟩],[⟨0,212⟩]⟩)
(.leaf ⟨[⟨0,320⟩],[],[⟨0,327⟩],[⟨0,218⟩]⟩)))
(.realPart 8
(.angle 8
(.imagPart 28
(.angle 4
(.leaf ⟨[⟨72,267⟩],[],[⟨0,367⟩],[⟨0,232⟩]⟩)
(.leaf ⟨[⟨20,262⟩],[],[⟨0,379⟩],[⟨0,221⟩]⟩))
(.angle 4
(.angle 2
(.imagPart 30
(.leaf ⟨[⟨59,275⟩],[],[⟨0,386⟩],[⟨0,231⟩]⟩)
(.leaf ⟨[⟨71,268⟩],[],[⟨0,395⟩],[⟨0,218⟩]⟩))
(.leaf ⟨[⟨69,255⟩],[],[⟨0,392⟩],[⟨0,208⟩]⟩))
(.angle 6
(.leaf ⟨[⟨36,255⟩],[],[⟨0,399⟩],[⟨0,205⟩]⟩)
(.leaf ⟨[⟨8,254⟩],[],[⟨0,405⟩],[⟨0,201⟩]⟩))))
(.angle 12
(.imagPart 28
(.leaf ⟨[⟨0,259⟩],[],[⟨0,391⟩],[⟨0,211⟩]⟩)
(.leaf ⟨[⟨15,239⟩],[],[⟨0,410⟩],[⟨0,190⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨0,257⟩],[],[⟨0,403⟩],[⟨0,200⟩]⟩)
(.leaf ⟨[⟨0,241⟩],[],[⟨0,420⟩],[⟨0,181⟩]⟩))))
(.angle 8
(.imagPart 28
(.leaf ⟨[⟨79,323⟩],[],[⟨0,346⟩],[⟨0,223⟩]⟩)
(.angle 4
(.leaf ⟨[⟨87,318⟩],[],[⟨0,365⟩],[⟨0,213⟩]⟩)
(.leaf ⟨[⟨45,320⟩],[],[⟨0,375⟩],[⟨0,204⟩]⟩)))
(.leaf ⟨[⟨41,285⟩],[],[⟨0,363⟩],[⟨0,173⟩]⟩))))
(.angle 8
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨41,394⟩],[],[⟨0,279⟩],[⟨0,222⟩]⟩)
(.leaf ⟨[⟨41,450⟩],[],[⟨0,234⟩],[⟨0,185⟩]⟩))
(.realPart 24
(.imagPart 28
(.leaf ⟨[⟨62,389⟩],[],[⟨0,312⟩],[⟨0,202⟩]⟩)
(.leaf ⟨[⟨86,382⟩],[],[⟨0,328⟩],[⟨0,182⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨60,446⟩],[],[⟨0,267⟩],[⟨0,166⟩]⟩)
(.leaf ⟨[⟨83,441⟩],[],[⟨0,282⟩],[⟨0,147⟩]⟩))))
(.realPart 24
(.leaf ⟨[⟨0,104⟩,⟨104,358⟩],[],[⟨0,275⟩],[⟨0,147⟩]⟩)
(.imagPart 24
(.leaf ⟨[⟨0,446⟩],[],[⟨0,232⟩],[⟨0,163⟩]⟩)
(.leaf ⟨[⟨0,438⟩],[],[⟨0,254⟩],[⟨0,117⟩]⟩))))))
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.realPart 8
(.angle 18
(.imagPart 2
(.leaf ⟨[⟨0,161⟩],[⟨0,165⟩],[⟨0,213⟩],[⟨0,317⟩]⟩)
(.leaf ⟨[⟨0,228⟩],[⟨0,160⟩],[⟨0,241⟩],[⟨0,308⟩]⟩))
(.leaf ⟨[⟨0,136⟩],[⟨0,168⟩],[⟨0,198⟩],[⟨0,294⟩]⟩))
(.realPart 12
(.leaf ⟨[⟨0,86⟩],[⟨0,160⟩],[⟨0,234⟩],[⟨0,307⟩]⟩)
(.leaf ⟨[⟨0,84⟩],[⟨0,160⟩],[⟨0,236⟩],[⟨0,303⟩]⟩)))
(.realPart 8
(.angle 22
(.leaf ⟨[⟨0,161⟩],[⟨0,179⟩],[⟨0,194⟩],[⟨0,284⟩]⟩)
(.leaf ⟨[⟨0,177⟩],[⟨0,189⟩],[⟨0,190⟩],[⟨0,274⟩]⟩))
(.angle 22
(.leaf ⟨[⟨0,145⟩],[⟨0,179⟩],[⟨0,223⟩],[⟨0,285⟩]⟩)
(.leaf ⟨[⟨0,176⟩],[⟨0,190⟩],[⟨0,221⟩],[⟨0,277⟩]⟩))))
(.angle 20
(.realPart 8
(.leaf ⟨[⟨0,215⟩],[⟨0,147⟩],[⟨0,244⟩],[⟨0,277⟩]⟩)
(.leaf ⟨[⟨0,208⟩],[⟨0,147⟩],[⟨0,258⟩],[⟨0,278⟩]⟩))
(.leaf ⟨[⟨0,182⟩],[⟨0,162⟩],[⟨0,200⟩],[⟨0,238⟩]⟩)))
(.imagPart 4
(.angle 28
(.realPart 8
(.angle 26
(.leaf ⟨[⟨0,187⟩],[⟨0,199⟩],[⟨0,184⟩],[⟨0,264⟩]⟩)
(.leaf ⟨[⟨0,194⟩],[⟨0,208⟩],[⟨0,178⟩],[⟨0,254⟩]⟩))
(.leaf ⟨[⟨0,151⟩],[⟨0,201⟩],[⟨0,192⟩],[⟨0,258⟩]⟩))
(.realPart 8
(.angle 30
(.leaf ⟨[⟨0,199⟩],[⟨0,217⟩],[⟨0,171⟩],[⟨0,244⟩]⟩)
(.leaf ⟨[⟨0,203⟩],[⟨0,225⟩],[⟨0,164⟩],[⟨0,234⟩]⟩))
(.leaf ⟨[⟨0,181⟩],[⟨0,220⟩],[⟨0,175⟩],[⟨0,238⟩]⟩)))
(.angle 28
(.leaf ⟨[⟨0,196⟩],[⟨0,180⟩],[⟨0,192⟩],[⟨0,221⟩]⟩)
(.leaf ⟨[⟨0,205⟩],[⟨0,197⟩],[⟨0,182⟩],[⟨0,205⟩]⟩))))
(.angle 24
(.angle 20
(.leaf ⟨[⟨0,241⟩],[⟨0,119⟩],[⟨0,249⟩],[⟨0,221⟩]⟩)
(.leaf ⟨[⟨0,231⟩],[⟨0,135⟩],[⟨0,253⟩],[⟨0,207⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,194⟩],[⟨0,147⟩],[⟨0,311⟩],[⟨0,185⟩]⟩)
(.leaf ⟨[⟨0,272⟩],[⟨0,162⟩],[⟨0,292⟩],[⟨0,195⟩]⟩))))
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.realPart 24
(.realPart 20
(.leaf ⟨[⟨205,308⟩],[⟨0,158⟩],[⟨0,233⟩],[⟨0,297⟩]⟩)
(.leaf ⟨[⟨205,343⟩],[⟨0,156⟩],[⟨0,225⟩],[⟨0,290⟩]⟩))
(.leaf ⟨[⟨0,73⟩,⟨241,351⟩],[⟨0,145⟩],[⟨0,189⟩],[⟨0,264⟩]⟩))
(.realPart 24
(.realPart 20
(.leaf ⟨[⟨0,113⟩],[⟨0,183⟩],[⟨0,233⟩],[⟨0,282⟩]⟩)
(.leaf ⟨[⟨0,106⟩],[⟨0,181⟩],[⟨0,225⟩],[⟨0,276⟩]⟩))
(.realPart 28
(.leaf ⟨[⟨225,350⟩],[⟨0,178⟩],[⟨0,212⟩],[⟨0,267⟩]⟩)
(.leaf ⟨[⟨0,99⟩,⟨231,381⟩],[⟨0,174⟩],[⟨0,192⟩],[⟨0,256⟩]⟩))))
(.realPart 24
(.leaf ⟨[⟨0,88⟩,⟨211,289⟩],[⟨0,142⟩],[⟨0,232⟩],[⟨0,256⟩]⟩)
(.angle 20
(.leaf ⟨[⟨155,389⟩],[⟨0,139⟩],[⟨0,205⟩],[⟨0,245⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨208,369⟩],[⟨0,160⟩],[⟨0,209⟩],[⟨0,236⟩]⟩))))
(.imagPart 4
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,126⟩],[⟨0,197⟩],[⟨0,208⟩],[⟨0,256⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨0,127⟩],[⟨0,201⟩],[⟨0,214⟩],[⟨0,255⟩]⟩)
(.leaf ⟨[⟨0,121⟩,⟨257,349⟩],[⟨0,197⟩],[⟨0,194⟩],[⟨0,246⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,152⟩],[⟨0,218⟩],[⟨0,198⟩],[⟨0,239⟩]⟩)
(.angle 30
(.leaf ⟨[⟨0,146⟩],[⟨0,213⟩],[⟨0,209⟩],[⟨0,241⟩]⟩)
(.leaf ⟨[⟨0,155⟩],[⟨0,224⟩],[⟨0,206⟩],[⟨0,233⟩]⟩))))
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,297⟩],[],[⟨0,251⟩],[⟨0,241⟩]⟩)
(.leaf ⟨[⟨0,208⟩],[⟨0,181⟩],[⟨0,213⟩],[⟨0,226⟩]⟩))
(.leaf ⟨[⟨0,168⟩],[⟨0,188⟩],[⟨0,212⟩],[⟨0,213⟩]⟩))))
(.angle 24
(.leaf ⟨[⟨0,104⟩,⟨104,260⟩,⟨260,301⟩],[⟨0,110⟩],[⟨0,201⟩],[⟨0,193⟩]⟩)
(.realPart 24
(.leaf ⟨[⟨0,312⟩],[⟨0,159⟩],[⟨0,263⟩],[⟨0,194⟩]⟩)
(.leaf ⟨[⟨0,312⟩],[⟨0,150⟩],[⟨0,198⟩],[⟨0,172⟩]⟩)))))
(.realPart 16
(.angle 24
(.imagPart 24
(.realPart 8
(.leaf ⟨[⟨0,216⟩],[⟨0,59⟩],[⟨0,371⟩],[⟨0,184⟩]⟩)
(.leaf ⟨[⟨0,308⟩],[],[⟨0,343⟩],[⟨0,190⟩]⟩))
(.angle 20
(.imagPart 28
(.leaf ⟨[⟨0,256⟩],[],[⟨0,369⟩],[⟨0,177⟩]⟩)
(.leaf ⟨[⟨0,245⟩],[],[⟨0,388⟩],[⟨0,162⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨0,257⟩],[],[⟨0,378⟩],[⟨0,167⟩]⟩)
(.leaf ⟨[⟨0,250⟩],[],[⟨0,395⟩],[⟨0,152⟩]⟩))))
(.imagPart 24
(.leaf ⟨[⟨0,216⟩],[⟨0,90⟩],[⟨0,338⟩],[⟨0,147⟩]⟩)
(.angle 28
(.leaf ⟨[⟨0,223⟩],[⟨0,48⟩],[⟨0,383⟩],[⟨0,133⟩]⟩)
(.leaf ⟨[⟨0,231⟩],[⟨0,60⟩],[⟨0,384⟩],[⟨0,118⟩]⟩))))
(.imagPart 24
(.angle 24
(.leaf ⟨[⟨0,376⟩],[⟨0,83⟩],[⟨0,227⟩],[⟨0,140⟩]⟩)
(.leaf ⟨[⟨0,357⟩],[⟨0,117⟩],[⟨0,221⟩],[⟨0,116⟩]⟩))
(.angle 24
(.realPart 24
(.leaf ⟨[⟨0,375⟩],[],[⟨0,311⟩],[⟨0,122⟩]⟩)
(.leaf ⟨[⟨0,440⟩],[⟨0,51⟩],[⟨0,240⟩],[⟨0,90⟩]⟩))
(.realPart 24
(.leaf ⟨[⟨0,376⟩],[⟨0,79⟩],[⟨0,305⟩],[⟨0,93⟩]⟩)
(.leaf ⟨[⟨0,438⟩],[⟨0,89⟩],[⟨0,219⟩],[⟨0,61⟩]⟩)))))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem row021 : Covered 21 779 root :=
  ⟨tree021,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

set_option maxRecDepth 60000 in
def tree022 : Tree :=
(.angle 16
(.imagPart 16
(.angle 8
(.imagPart 8
(.realPart 16
(.realPart 8
(.imagPart 4
(.angle 4
(.angle 2
(.realPart 4
(.leaf ⟨[⟨103,264⟩],[],[⟨0,240⟩],[⟨0,403⟩]⟩)
(.leaf ⟨[⟨98,296⟩],[],[⟨0,243⟩],[⟨0,393⟩]⟩))
(.imagPart 2
(.leaf ⟨[⟨113,268⟩],[⟨0,48⟩],[⟨0,229⟩],[⟨0,383⟩]⟩)
(.leaf ⟨[⟨99,276⟩],[⟨0,46⟩],[⟨0,244⟩],[⟨0,374⟩]⟩)))
(.imagPart 2
(.angle 6
(.leaf ⟨[⟨129,260⟩],[⟨0,74⟩],[⟨0,229⟩],[⟨0,375⟩]⟩)
(.leaf ⟨[⟨0,32⟩,⟨142,251⟩],[⟨0,94⟩],[⟨0,230⟩],[⟨0,367⟩]⟩))
(.angle 6
(.leaf ⟨[⟨112,270⟩],[⟨0,71⟩],[⟨0,245⟩],[⟨0,366⟩]⟩)
(.leaf ⟨[⟨119,264⟩],[⟨0,90⟩],[⟨0,247⟩],[⟨0,358⟩]⟩))))
(.angle 4
(.angle 2
(.leaf ⟨[⟨76,281⟩],[],[⟨0,251⟩],[⟨0,364⟩]⟩)
(.leaf ⟨[⟨95,276⟩],[⟨0,38⟩],[⟨0,253⟩],[⟨0,355⟩]⟩))
(.angle 6
(.leaf ⟨[⟨105,271⟩],[⟨0,61⟩],[⟨0,256⟩],[⟨0,347⟩]⟩)
(.leaf ⟨[⟨108,266⟩],[⟨0,80⟩],[⟨0,259⟩],[⟨0,338⟩]⟩))))
(.imagPart 4
(.angle 4
(.angle 2
(.leaf ⟨[⟨94,327⟩],[],[⟨0,229⟩],[⟨0,364⟩]⟩)
(.leaf ⟨[⟨117,320⟩],[⟨0,41⟩],[⟨0,231⟩],[⟨0,358⟩]⟩))
(.angle 6
(.leaf ⟨[⟨134,313⟩],[⟨0,65⟩],[⟨0,233⟩],[⟨0,351⟩]⟩)
(.leaf ⟨[⟨148,305⟩],[⟨0,85⟩],[⟨0,234⟩],[⟨0,344⟩]⟩)))
(.angle 4
(.leaf ⟨[⟨95,333⟩],[],[⟨0,250⟩],[⟨0,341⟩]⟩)
(.leaf ⟨[⟨121,323⟩],[⟨0,61⟩],[⟨0,255⟩],[⟨0,327⟩]⟩))))
(.realPart 24
(.angle 4
(.imagPart 4
(.leaf ⟨[⟨117,380⟩],[],[⟨0,211⟩],[⟨0,332⟩]⟩)
(.leaf ⟨[⟨93,391⟩],[],[⟨0,230⟩],[⟨0,314⟩]⟩))
(.imagPart 4
(.leaf ⟨[⟨153,366⟩],[⟨0,63⟩],[⟨0,217⟩],[⟨0,324⟩]⟩)
(.leaf ⟨[⟨120,380⟩],[⟨0,59⟩],[⟨0,237⟩],[⟨0,306⟩]⟩)))
(.angle 4
(.imagPart 4
(.angle 2
(.leaf ⟨[⟨89,445⟩],[],[⟨0,177⟩],[⟨0,297⟩]⟩)
(.leaf ⟨[⟨111,439⟩],[],[⟨0,181⟩],[⟨0,295⟩]⟩))
(.leaf ⟨[⟨93,447⟩],[],[⟨0,193⟩],[⟨0,276⟩]⟩))
(.imagPart 4
(.leaf ⟨[⟨151,426⟩],[⟨0,60⟩],[⟨0,182⟩],[⟨0,289⟩]⟩)
(.leaf ⟨[⟨121,437⟩],[⟨0,56⟩],[⟨0,199⟩],[⟨0,270⟩]⟩)))))
(.realPart 16
(.realPart 8
(.angle 4
(.realPart 4
(.leaf ⟨[⟨77,285⟩],[],[⟨0,300⟩],[⟨0,338⟩]⟩)
(.leaf ⟨[⟨75,313⟩],[],[⟨0,296⟩],[⟨0,331⟩]⟩))
(.leaf ⟨[⟨90,278⟩],[⟨0,47⟩],[⟨0,283⟩],[⟨0,297⟩]⟩))
(.angle 4
(.leaf ⟨[⟨73,342⟩],[],[⟨0,272⟩],[⟨0,305⟩]⟩)
(.leaf ⟨[⟨86,335⟩],[],[⟨0,279⟩],[⟨0,292⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨100,390⟩],[],[⟨0,246⟩],[⟨0,271⟩]⟩)
(.angle 4
(.leaf ⟨[⟨72,452⟩],[],[⟨0,210⟩],[⟨0,242⟩]⟩)
(.leaf ⟨[⟨89,445⟩],[⟨0,44⟩],[⟨0,213⟩],[⟨0,234⟩]⟩)))))
(.imagPart 8
(.realPart 16
(.angle 12
(.imagPart 4
(.realPart 8
(.imagPart 2
(.angle 10
(.leaf ⟨[⟨0,45⟩,⟨152,242⟩],[⟨0,111⟩],[⟨0,230⟩],[⟨0,358⟩]⟩)
(.leaf ⟨[⟨0,61⟩,⟨158,232⟩],[⟨0,127⟩],[⟨0,229⟩],[⟨0,349⟩]⟩))
(.angle 10
(.leaf ⟨[⟨121,258⟩],[⟨0,107⟩],[⟨0,248⟩],[⟨0,349⟩]⟩)
(.leaf ⟨[⟨111,253⟩],[⟨0,123⟩],[⟨0,250⟩],[⟨0,340⟩]⟩)))
(.angle 10
(.leaf ⟨[⟨160,295⟩],[⟨0,102⟩],[⟨0,235⟩],[⟨0,337⟩]⟩)
(.leaf ⟨[⟨0,55⟩,⟨169,285⟩],[⟨0,118⟩],[⟨0,236⟩],[⟨0,330⟩]⟩)))
(.realPart 8
(.leaf ⟨[⟨0,47⟩,⟨140,245⟩],[⟨0,96⟩],[⟨0,252⟩],[⟨0,319⟩]⟩)
(.leaf ⟨[⟨131,310⟩],[⟨0,96⟩],[⟨0,259⟩],[⟨0,313⟩]⟩)))
(.imagPart 4
(.realPart 8
(.imagPart 2
(.angle 14
(.leaf ⟨[⟨0,81⟩,⟨160,221⟩],[⟨0,141⟩],[⟨0,228⟩],[⟨0,340⟩]⟩)
(.leaf ⟨[⟨0,115⟩],[⟨0,154⟩],[⟨0,227⟩],[⟨0,330⟩]⟩))
(.leaf ⟨[⟨0,79⟩,⟨163,216⟩],[⟨0,137⟩],[⟨0,237⟩],[⟨0,321⟩]⟩))
(.angle 14
(.leaf ⟨[⟨0,69⟩,⟨178,274⟩],[⟨0,132⟩],[⟨0,236⟩],[⟨0,322⟩]⟩)
(.leaf ⟨[⟨0,86⟩,⟨184,261⟩],[⟨0,145⟩],[⟨0,237⟩],[⟨0,314⟩]⟩)))
(.realPart 8
(.leaf ⟨[⟨104,233⟩],[⟨0,124⟩],[⟨0,254⟩],[⟨0,301⟩]⟩)
(.leaf ⟨[⟨104,298⟩],[⟨0,124⟩],[⟨0,263⟩],[⟨0,298⟩]⟩))))
(.imagPart 4
(.realPart 24
(.angle 12
(.leaf ⟨[⟨0,35⟩,⟨181,347⟩],[⟨0,99⟩],[⟨0,223⟩],[⟨0,315⟩]⟩)
(.leaf ⟨[⟨0,57⟩,⟨206,323⟩],[⟨0,128⟩],[⟨0,226⟩],[⟨0,303⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,35⟩,⟨178,409⟩],[⟨0,94⟩],[⟨0,188⟩],[⟨0,283⟩]⟩)
(.leaf ⟨[⟨0,56⟩,⟨204,389⟩],[⟨0,123⟩],[⟨0,192⟩],[⟨0,276⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,33⟩,⟨173,349⟩],[⟨0,91⟩],[⟨0,236⟩],[⟨0,285⟩]⟩)
(.angle 12
(.leaf ⟨[⟨137,425⟩],[⟨0,90⟩],[⟨0,204⟩],[⟨0,264⟩]⟩)
(.leaf ⟨[⟨145,412⟩],[⟨0,117⟩],[⟨0,208⟩],[⟨0,257⟩]⟩)))))
(.realPart 16
(.angle 12
(.leaf ⟨[⟨0,104⟩,⟨104,265⟩],[⟨0,76⟩],[⟨0,252⟩],[⟨0,254⟩]⟩)
(.leaf ⟨[⟨0,257⟩],[⟨0,100⟩],[⟨0,255⟩],[⟨0,240⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,52⟩,⟨104,374⟩],[⟨0,72⟩],[⟨0,216⟩],[⟨0,227⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨104,361⟩],[⟨0,95⟩],[⟨0,218⟩],[⟨0,218⟩]⟩)))))
(.realPart 16
(.imagPart 24
(.angle 8
(.realPart 8
(.angle 4
(.leaf ⟨[⟨46,287⟩],[],[⟨0,332⟩],[⟨0,265⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨104,278⟩],[],[⟨0,344⟩],[⟨0,250⟩]⟩))
(.leaf ⟨[⟨52,339⟩],[],[⟨0,316⟩],[⟨0,250⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,247⟩],[],[⟨0,353⟩],[⟨0,218⟩]⟩)
(.leaf ⟨[⟨0,327⟩],[],[⟨0,332⟩],[⟨0,223⟩]⟩)))
(.realPart 8
(.angle 8
(.imagPart 28
(.angle 4
(.leaf ⟨[⟨70,276⟩],[],[⟨0,371⟩],[⟨0,239⟩]⟩)
(.leaf ⟨[⟨12,272⟩],[],[⟨0,384⟩],[⟨0,228⟩]⟩))
(.angle 4
(.angle 2
(.realPart 4
(.leaf ⟨[⟨80,267⟩],[],[⟨0,411⟩],[⟨0,237⟩]⟩)
(.leaf ⟨[⟨75,299⟩],[],[⟨0,400⟩],[⟨0,239⟩]⟩))
(.leaf ⟨[⟨64,266⟩],[],[⟨0,396⟩],[⟨0,216⟩]⟩))
(.angle 6
(.leaf ⟨[⟨29,265⟩],[],[⟨0,403⟩],[⟨0,212⟩]⟩)
(.leaf ⟨[⟨3,265⟩],[],[⟨0,409⟩],[⟨0,208⟩]⟩))))
(.angle 12
(.imagPart 28
(.leaf ⟨[⟨0,268⟩],[],[⟨0,396⟩],[⟨0,217⟩]⟩)
(.leaf ⟨[⟨8,251⟩],[],[⟨0,414⟩],[⟨0,197⟩]⟩))
(.leaf ⟨[⟨0,212⟩],[⟨0,12⟩],[⟨0,407⟩],[⟨0,178⟩]⟩)))
(.angle 8
(.imagPart 28
(.leaf ⟨[⟨77,331⟩],[],[⟨0,351⟩],[⟨0,229⟩]⟩)
(.angle 4
(.leaf ⟨[⟨84,327⟩],[],[⟨0,369⟩],[⟨0,220⟩]⟩)
(.leaf ⟨[⟨38,328⟩],[],[⟨0,379⟩],[⟨0,210⟩]⟩)))
(.leaf ⟨[⟨19,296⟩],[],[⟨0,367⟩],[⟨0,179⟩]⟩))))
(.angle 8
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨40,400⟩],[],[⟨0,284⟩],[⟨0,228⟩]⟩)
(.leaf ⟨[⟨40,455⟩],[],[⟨0,240⟩],[⟨0,192⟩]⟩))
(.realPart 24
(.imagPart 28
(.leaf ⟨[⟨61,396⟩],[],[⟨0,317⟩],[⟨0,208⟩]⟩)
(.leaf ⟨[⟨84,389⟩],[],[⟨0,333⟩],[⟨0,188⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨59,452⟩],[],[⟨0,273⟩],[⟨0,172⟩]⟩)
(.leaf ⟨[⟨81,447⟩],[],[⟨0,288⟩],[⟨0,154⟩]⟩))))
(.realPart 24
(.leaf ⟨[⟨0,104⟩,⟨104,365⟩],[⟨0,8⟩],[⟨0,281⟩],[⟨0,153⟩]⟩)
(.imagPart 24
(.leaf ⟨[⟨0,451⟩],[],[⟨0,239⟩],[⟨0,169⟩]⟩)
(.leaf ⟨[⟨0,444⟩],[],[⟨0,261⟩],[⟨0,124⟩]⟩))))))
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.realPart 8
(.angle 18
(.realPart 4
(.leaf ⟨[⟨0,156⟩],[⟨0,161⟩],[⟨0,250⟩],[⟨0,327⟩]⟩)
(.leaf ⟨[⟨104,239⟩],[⟨0,162⟩],[⟨0,261⟩],[⟨0,324⟩]⟩))
(.leaf ⟨[⟨0,163⟩],[⟨0,170⟩],[⟨0,212⟩],[⟨0,299⟩]⟩))
(.angle 18
(.leaf ⟨[⟨0,107⟩],[⟨0,158⟩],[⟨0,236⟩],[⟨0,306⟩]⟩)
(.leaf ⟨[⟨0,138⟩],[⟨0,170⟩],[⟨0,236⟩],[⟨0,298⟩]⟩)))
(.realPart 8
(.angle 22
(.leaf ⟨[⟨0,183⟩],[⟨0,181⟩],[⟨0,208⟩],[⟨0,289⟩]⟩)
(.leaf ⟨[⟨0,194⟩],[⟨0,191⟩],[⟨0,204⟩],[⟨0,279⟩]⟩))
(.angle 22
(.leaf ⟨[⟨104,218⟩],[⟨0,182⟩],[⟨0,235⟩],[⟨0,289⟩]⟩)
(.leaf ⟨[⟨0,217⟩],[⟨0,193⟩],[⟨0,234⟩],[⟨0,280⟩]⟩))))
(.angle 20
(.realPart 8
(.leaf ⟨[⟨0,228⟩],[⟨0,148⟩],[⟨0,258⟩],[⟨0,282⟩]⟩)
(.leaf ⟨[⟨0,208⟩],[⟨0,149⟩],[⟨0,267⟩],[⟨0,282⟩]⟩))
(.leaf ⟨[⟨0,198⟩],[⟨0,164⟩],[⟨0,211⟩],[⟨0,242⟩]⟩)))
(.imagPart 4
(.angle 28
(.realPart 8
(.angle 26
(.leaf ⟨[⟨0,201⟩],[⟨0,201⟩],[⟨0,199⟩],[⟨0,268⟩]⟩)
(.leaf ⟨[⟨0,206⟩],[⟨0,211⟩],[⟨0,194⟩],[⟨0,258⟩]⟩))
(.leaf ⟨[⟨0,169⟩],[⟨0,203⟩],[⟨0,206⟩],[⟨0,261⟩]⟩))
(.realPart 8
(.angle 30
(.leaf ⟨[⟨0,210⟩],[⟨0,219⟩],[⟨0,187⟩],[⟨0,248⟩]⟩)
(.leaf ⟨[⟨0,213⟩],[⟨0,228⟩],[⟨0,179⟩],[⟨0,238⟩]⟩))
(.leaf ⟨[⟨0,197⟩],[⟨0,223⟩],[⟨0,191⟩],[⟨0,242⟩]⟩)))
(.angle 28
(.leaf ⟨[⟨0,208⟩],[⟨0,183⟩],[⟨0,205⟩],[⟨0,226⟩]⟩)
(.leaf ⟨[⟨0,215⟩],[⟨0,200⟩],[⟨0,196⟩],[⟨0,209⟩]⟩))))
(.angle 24
(.angle 20
(.leaf ⟨[⟨0,251⟩],[⟨0,121⟩],[⟨0,259⟩],[⟨0,226⟩]⟩)
(.leaf ⟨[⟨0,241⟩],[⟨0,138⟩],[⟨0,263⟩],[⟨0,212⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,204⟩],[⟨0,150⟩],[⟨0,322⟩],[⟨0,189⟩]⟩)
(.leaf ⟨[⟨0,280⟩],[⟨0,164⟩],[⟨0,301⟩],[⟨0,198⟩]⟩))))
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.realPart 24
(.realPart 20
(.leaf ⟨[⟨194,320⟩],[⟨0,160⟩],[⟨0,242⟩],[⟨0,300⟩]⟩)
(.leaf ⟨[⟨196,352⟩],[⟨0,158⟩],[⟨0,233⟩],[⟨0,293⟩]⟩))
(.leaf ⟨[⟨0,77⟩,⟨231,362⟩],[⟨0,148⟩],[⟨0,196⟩],[⟨0,268⟩]⟩))
(.realPart 24
(.realPart 20
(.leaf ⟨[⟨0,124⟩],[⟨0,185⟩],[⟨0,242⟩],[⟨0,285⟩]⟩)
(.leaf ⟨[⟨205,330⟩],[⟨0,183⟩],[⟨0,234⟩],[⟨0,279⟩]⟩))
(.realPart 28
(.leaf ⟨[⟨214,361⟩],[⟨0,181⟩],[⟨0,220⟩],[⟨0,271⟩]⟩)
(.leaf ⟨[⟨221,390⟩],[⟨0,177⟩],[⟨0,200⟩],[⟨0,259⟩]⟩))))
(.realPart 24
(.leaf ⟨[⟨0,94⟩,⟨195,304⟩],[⟨0,144⟩],[⟨0,239⟩],[⟨0,260⟩]⟩)
(.leaf ⟨[⟨0,83⟩,⟨212,365⟩],[⟨0,136⟩],[⟨0,199⟩],[⟨0,237⟩]⟩)))
(.imagPart 4
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,137⟩],[⟨0,200⟩],[⟨0,219⟩],[⟨0,259⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨0,138⟩],[⟨0,205⟩],[⟨0,222⟩],[⟨0,258⟩]⟩)
(.leaf ⟨[⟨0,129⟩,⟨241,362⟩],[⟨0,201⟩],[⟨0,202⟩],[⟨0,249⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,167⟩],[⟨0,221⟩],[⟨0,211⟩],[⟨0,242⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨0,174⟩],[⟨0,228⟩],[⟨0,219⟩],[⟨0,242⟩]⟩)
(.leaf ⟨[⟨0,154⟩],[⟨0,224⟩],[⟨0,204⟩],[⟨0,237⟩]⟩))))
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,308⟩],[],[⟨0,259⟩],[⟨0,245⟩]⟩)
(.leaf ⟨[⟨0,208⟩],[⟨0,184⟩],[⟨0,221⟩],[⟨0,229⟩]⟩))
(.leaf ⟨[⟨0,185⟩],[⟨0,192⟩],[⟨0,221⟩],[⟨0,216⟩]⟩))))
(.angle 24
(.leaf ⟨[⟨0,104⟩,⟨104,313⟩],[⟨0,113⟩],[⟨0,209⟩],[⟨0,197⟩]⟩)
(.realPart 24
(.leaf ⟨[⟨0,321⟩],[⟨0,162⟩],[⟨0,271⟩],[⟨0,197⟩]⟩)
(.leaf ⟨[⟨0,351⟩],[⟨0,154⟩],[⟨0,207⟩],[⟨0,176⟩]⟩)))))
(.realPart 16
(.angle 24
(.imagPart 24
(.realPart 8
(.leaf ⟨[⟨0,228⟩],[⟨0,63⟩],[⟨0,376⟩],[⟨0,189⟩]⟩)
(.leaf ⟨[⟨0,316⟩],[],[⟨0,348⟩],[⟨0,194⟩]⟩))
(.angle 20
(.imagPart 28
(.leaf ⟨[⟨0,266⟩],[],[⟨0,374⟩],[⟨0,183⟩]⟩)
(.leaf ⟨[⟨0,256⟩],[],[⟨0,393⟩],[⟨0,168⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨0,267⟩],[],[⟨0,383⟩],[⟨0,172⟩]⟩)
(.leaf ⟨[⟨0,260⟩],[],[⟨0,400⟩],[⟨0,157⟩]⟩))))
(.imagPart 24
(.leaf ⟨[⟨0,226⟩],[⟨0,94⟩],[⟨0,344⟩],[⟨0,151⟩]⟩)
(.angle 28
(.leaf ⟨[⟨0,234⟩],[⟨0,53⟩],[⟨0,388⟩],[⟨0,138⟩]⟩)
(.leaf ⟨[⟨0,242⟩],[⟨0,65⟩],[⟨0,390⟩],[⟨0,122⟩]⟩))))
(.angle 24
(.realPart 24
(.leaf ⟨[⟨0,360⟩],[⟨0,46⟩],[⟨0,277⟩],[⟨0,125⟩]⟩)
(.imagPart 24
(.leaf ⟨[⟨0,438⟩],[],[⟨0,235⟩],[⟨0,146⟩]⟩)
(.leaf ⟨[⟨0,445⟩],[⟨0,53⟩],[⟨0,248⟩],[⟨0,96⟩]⟩)))
(.imagPart 24
(.leaf ⟨[⟨0,364⟩],[⟨0,121⟩],[⟨0,230⟩],[⟨0,121⟩]⟩)
(.realPart 24
(.leaf ⟨[⟨0,382⟩],[⟨0,83⟩],[⟨0,313⟩],[⟨0,97⟩]⟩)
(.leaf ⟨[⟨0,442⟩],[⟨0,92⟩],[⟨0,230⟩],[⟨0,67⟩]⟩)))))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem row022 : Covered 22 804 root :=
  ⟨tree022,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

set_option maxRecDepth 60000 in
def tree023 : Tree :=
(.angle 16
(.imagPart 16
(.angle 8
(.imagPart 8
(.realPart 16
(.realPart 8
(.imagPart 4
(.angle 4
(.angle 2
(.realPart 4
(.imagPart 2
(.leaf ⟨[⟨88,284⟩],[],[⟨0,257⟩],[⟨0,416⟩]⟩)
(.leaf ⟨[⟨77,290⟩],[],[⟨0,273⟩],[⟨0,407⟩]⟩))
(.leaf ⟨[⟨95,304⟩],[],[⟨0,251⟩],[⟨0,396⟩]⟩))
(.imagPart 2
(.leaf ⟨[⟨110,277⟩],[⟨0,49⟩],[⟨0,237⟩],[⟨0,387⟩]⟩)
(.leaf ⟨[⟨97,284⟩],[⟨0,47⟩],[⟨0,252⟩],[⟨0,378⟩]⟩)))
(.imagPart 2
(.angle 6
(.leaf ⟨[⟨126,270⟩],[⟨0,74⟩],[⟨0,238⟩],[⟨0,379⟩]⟩)
(.leaf ⟨[⟨0,33⟩,⟨137,262⟩],[⟨0,95⟩],[⟨0,239⟩],[⟨0,370⟩]⟩))
(.angle 6
(.leaf ⟨[⟨109,279⟩],[⟨0,72⟩],[⟨0,254⟩],[⟨0,370⟩]⟩)
(.leaf ⟨[⟨115,273⟩],[⟨0,91⟩],[⟨0,256⟩],[⟨0,362⟩]⟩))))
(.angle 4
(.angle 2
(.leaf ⟨[⟨75,289⟩],[],[⟨0,258⟩],[⟨0,368⟩]⟩)
(.leaf ⟨[⟨93,284⟩],[⟨0,39⟩],[⟨0,261⟩],[⟨0,359⟩]⟩))
(.angle 6
(.leaf ⟨[⟨102,279⟩],[⟨0,62⟩],[⟨0,264⟩],[⟨0,351⟩]⟩)
(.leaf ⟨[⟨104,275⟩],[⟨0,81⟩],[⟨0,267⟩],[⟨0,342⟩]⟩))))
(.imagPart 4
(.angle 4
(.angle 2
(.leaf ⟨[⟨92,335⟩],[],[⟨0,235⟩],[⟨0,368⟩]⟩)
(.leaf ⟨[⟨115,328⟩],[⟨0,42⟩],[⟨0,238⟩],[⟨0,361⟩]⟩))
(.angle 6
(.leaf ⟨[⟨131,321⟩],[⟨0,66⟩],[⟨0,240⟩],[⟨0,355⟩]⟩)
(.leaf ⟨[⟨144,314⟩],[⟨0,86⟩],[⟨0,242⟩],[⟨0,348⟩]⟩)))
(.angle 4
(.leaf ⟨[⟨94,341⟩],[],[⟨0,256⟩],[⟨0,345⟩]⟩)
(.leaf ⟨[⟨119,330⟩],[⟨0,62⟩],[⟨0,261⟩],[⟨0,331⟩]⟩))))
(.realPart 24
(.angle 4
(.imagPart 4
(.angle 2
(.leaf ⟨[⟨89,393⟩],[],[⟨0,218⟩],[⟨0,340⟩]⟩)
(.leaf ⟨[⟨112,387⟩],[⟨0,41⟩],[⟨0,222⟩],[⟨0,336⟩]⟩))
(.leaf ⟨[⟨92,397⟩],[],[⟨0,236⟩],[⟨0,319⟩]⟩))
(.imagPart 4
(.leaf ⟨[⟨151,373⟩],[⟨0,64⟩],[⟨0,224⟩],[⟨0,328⟩]⟩)
(.leaf ⟨[⟨118,387⟩],[⟨0,60⟩],[⟨0,243⟩],[⟨0,310⟩]⟩)))
(.angle 4
(.imagPart 4
(.angle 2
(.leaf ⟨[⟨87,450⟩],[],[⟨0,184⟩],[⟨0,302⟩]⟩)
(.leaf ⟨[⟨110,445⟩],[⟨0,40⟩],[⟨0,187⟩],[⟨0,300⟩]⟩))
(.leaf ⟨[⟨92,452⟩],[],[⟨0,200⟩],[⟨0,281⟩]⟩))
(.imagPart 4
(.leaf ⟨[⟨0,15⟩,⟨149,432⟩],[⟨0,61⟩],[⟨0,189⟩],[⟨0,293⟩]⟩)
(.leaf ⟨[⟨119,442⟩],[⟨0,57⟩],[⟨0,205⟩],[⟨0,275⟩]⟩)))))
(.realPart 16
(.realPart 8
(.angle 4
(.realPart 4
(.leaf ⟨[⟨76,293⟩],[],[⟨0,307⟩],[⟨0,343⟩]⟩)
(.leaf ⟨[⟨74,321⟩],[],[⟨0,302⟩],[⟨0,335⟩]⟩))
(.leaf ⟨[⟨88,286⟩],[⟨0,48⟩],[⟨0,290⟩],[⟨0,302⟩]⟩))
(.angle 4
(.leaf ⟨[⟨73,349⟩],[],[⟨0,278⟩],[⟨0,310⟩]⟩)
(.leaf ⟨[⟨84,342⟩],[],[⟨0,285⟩],[⟨0,296⟩]⟩)))
(.realPart 24
(.angle 4
(.leaf ⟨[⟨72,403⟩],[],[⟨0,254⟩],[⟨0,285⟩]⟩)
(.leaf ⟨[⟨85,396⟩],[],[⟨0,261⟩],[⟨0,275⟩]⟩))
(.angle 4
(.leaf ⟨[⟨72,457⟩],[],[⟨0,216⟩],[⟨0,248⟩]⟩)
(.leaf ⟨[⟨88,450⟩],[⟨0,45⟩],[⟨0,220⟩],[⟨0,240⟩]⟩)))))
(.imagPart 8
(.realPart 16
(.angle 12
(.imagPart 4
(.realPart 8
(.realPart 4
(.angle 10
(.leaf ⟨[⟨0,45⟩,⟨157,245⟩],[⟨0,106⟩],[⟨0,258⟩],[⟨0,371⟩]⟩)
(.leaf ⟨[⟨0,61⟩,⟨160,237⟩],[⟨0,122⟩],[⟨0,260⟩],[⟨0,361⟩]⟩))
(.angle 10
(.leaf ⟨[⟨149,280⟩],[⟨0,106⟩],[⟨0,262⟩],[⟨0,364⟩]⟩)
(.leaf ⟨[⟨153,273⟩],[⟨0,122⟩],[⟨0,265⟩],[⟨0,355⟩]⟩)))
(.angle 10
(.leaf ⟨[⟨154,305⟩],[⟨0,103⟩],[⟨0,243⟩],[⟨0,341⟩]⟩)
(.leaf ⟨[⟨0,58⟩,⟨162,296⟩],[⟨0,119⟩],[⟨0,244⟩],[⟨0,333⟩]⟩)))
(.realPart 8
(.leaf ⟨[⟨0,50⟩,⟨133,256⟩],[⟨0,98⟩],[⟨0,261⟩],[⟨0,324⟩]⟩)
(.leaf ⟨[⟨126,319⟩],[⟨0,97⟩],[⟨0,266⟩],[⟨0,317⟩]⟩)))
(.imagPart 4
(.realPart 8
(.imagPart 2
(.angle 14
(.leaf ⟨[⟨0,88⟩,⟨143,238⟩],[⟨0,143⟩],[⟨0,240⟩],[⟨0,343⟩]⟩)
(.leaf ⟨[⟨104,231⟩],[⟨0,156⟩],[⟨0,240⟩],[⟨0,334⟩]⟩))
(.leaf ⟨[⟨0,87⟩,⟨145,234⟩],[⟨0,138⟩],[⟨0,248⟩],[⟨0,325⟩]⟩))
(.angle 14
(.leaf ⟨[⟨0,74⟩,⟨167,287⟩],[⟨0,134⟩],[⟨0,245⟩],[⟨0,326⟩]⟩)
(.leaf ⟨[⟨0,93⟩,⟨168,276⟩],[⟨0,147⟩],[⟨0,246⟩],[⟨0,318⟩]⟩)))
(.realPart 8
(.leaf ⟨[⟨104,246⟩],[⟨0,126⟩],[⟨0,265⟩],[⟨0,305⟩]⟩)
(.leaf ⟨[⟨104,307⟩],[⟨0,126⟩],[⟨0,271⟩],[⟨0,302⟩]⟩))))
(.imagPart 4
(.realPart 24
(.angle 12
(.leaf ⟨[⟨0,36⟩,⟨176,356⟩],[⟨0,100⟩],[⟨0,230⟩],[⟨0,318⟩]⟩)
(.leaf ⟨[⟨0,60⟩,⟨199,334⟩],[⟨0,130⟩],[⟨0,233⟩],[⟨0,307⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,36⟩,⟨175,416⟩],[⟨0,96⟩],[⟨0,194⟩],[⟨0,287⟩]⟩)
(.leaf ⟨[⟨0,58⟩,⟨199,397⟩],[⟨0,125⟩],[⟨0,199⟩],[⟨0,280⟩]⟩)))
(.angle 12
(.realPart 24
(.leaf ⟨[⟨129,376⟩],[⟨0,95⟩],[⟨0,250⟩],[⟨0,300⟩]⟩)
(.leaf ⟨[⟨134,431⟩],[⟨0,91⟩],[⟨0,210⟩],[⟨0,268⟩]⟩))
(.leaf ⟨[⟨0,75⟩,⟨167,341⟩],[⟨0,115⟩],[⟨0,215⟩],[⟨0,261⟩]⟩))))
(.realPart 16
(.angle 12
(.leaf ⟨[⟨0,104⟩,⟨104,274⟩],[⟨0,77⟩],[⟨0,260⟩],[⟨0,259⟩]⟩)
(.leaf ⟨[⟨0,266⟩],[⟨0,102⟩],[⟨0,264⟩],[⟨0,245⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,104⟩,⟨104,381⟩],[],[⟨0,223⟩],[⟨0,232⟩]⟩)
(.leaf ⟨[⟨0,208⟩,⟨208,368⟩],[⟨0,97⟩],[⟨0,225⟩],[⟨0,223⟩]⟩)))))
(.realPart 16
(.imagPart 24
(.angle 8
(.realPart 8
(.angle 4
(.leaf ⟨[⟨45,295⟩],[],[⟨0,337⟩],[⟨0,272⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨104,286⟩],[],[⟨0,349⟩],[⟨0,256⟩]⟩))
(.leaf ⟨[⟨51,346⟩],[],[⟨0,320⟩],[⟨0,255⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,258⟩],[],[⟨0,358⟩],[⟨0,224⟩]⟩)
(.leaf ⟨[⟨0,334⟩],[],[⟨0,337⟩],[⟨0,227⟩]⟩)))
(.realPart 8
(.angle 8
(.imagPart 28
(.angle 4
(.leaf ⟨[⟨67,285⟩],[],[⟨0,375⟩],[⟨0,247⟩]⟩)
(.leaf ⟨[⟨6,281⟩],[],[⟨0,388⟩],[⟨0,235⟩]⟩))
(.angle 4
(.angle 2
(.realPart 4
(.leaf ⟨[⟨77,276⟩],[],[⟨0,415⟩],[⟨0,245⟩]⟩)
(.leaf ⟨[⟨72,307⟩],[],[⟨0,403⟩],[⟨0,246⟩]⟩))
(.leaf ⟨[⟨60,275⟩],[],[⟨0,400⟩],[⟨0,224⟩]⟩))
(.angle 6
(.leaf ⟨[⟨22,275⟩],[],[⟨0,407⟩],[⟨0,219⟩]⟩)
(.leaf ⟨[⟨0,275⟩],[],[⟨0,413⟩],[⟨0,215⟩]⟩))))
(.angle 12
(.imagPart 28
(.leaf ⟨[⟨0,277⟩],[],[⟨0,400⟩],[⟨0,224⟩]⟩)
(.leaf ⟨[⟨2,262⟩],[],[⟨0,418⟩],[⟨0,203⟩]⟩))
(.leaf ⟨[⟨0,228⟩],[⟨0,15⟩],[⟨0,411⟩],[⟨0,184⟩]⟩)))
(.angle 8
(.imagPart 28
(.leaf ⟨[⟨75,339⟩],[],[⟨0,355⟩],[⟨0,234⟩]⟩)
(.angle 4
(.leaf ⟨[⟨82,335⟩],[],[⟨0,373⟩],[⟨0,226⟩]⟩)
(.leaf ⟨[⟨33,336⟩],[],[⟨0,383⟩],[⟨0,216⟩]⟩)))
(.leaf ⟨[⟨6,306⟩],[],[⟨0,372⟩],[⟨0,184⟩]⟩))))
(.angle 8
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨40,405⟩],[],[⟨0,289⟩],[⟨0,233⟩]⟩)
(.leaf ⟨[⟨39,460⟩],[],[⟨0,246⟩],[⟨0,198⟩]⟩))
(.realPart 24
(.imagPart 28
(.leaf ⟨[⟨59,402⟩],[],[⟨0,322⟩],[⟨0,213⟩]⟩)
(.leaf ⟨[⟨83,395⟩],[],[⟨0,337⟩],[⟨0,193⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨58,457⟩],[],[⟨0,278⟩],[⟨0,179⟩]⟩)
(.angle 4
(.leaf ⟨[⟨68,454⟩],[],[⟨0,300⟩],[⟨0,173⟩]⟩)
(.leaf ⟨[⟨5,458⟩],[],[⟨0,300⟩],[⟨0,161⟩]⟩)))))
(.realPart 24
(.imagPart 24
(.leaf ⟨[⟨0,399⟩],[],[⟨0,297⟩],[⟨0,207⟩]⟩)
(.leaf ⟨[⟨0,387⟩],[],[⟨0,324⟩],[⟨0,161⟩]⟩))
(.imagPart 24
(.leaf ⟨[⟨0,455⟩],[],[⟨0,245⟩],[⟨0,175⟩]⟩)
(.leaf ⟨[⟨0,449⟩],[],[⟨0,268⟩],[⟨0,130⟩]⟩))))))
(.imagPart 16
(.angle 24
(.imagPart 8
(.realPart 16
(.imagPart 4
(.angle 20
(.realPart 8
(.angle 18
(.leaf ⟨[⟨0,172⟩],[⟨0,160⟩],[⟨0,227⟩],[⟨0,313⟩]⟩)
(.leaf ⟨[⟨0,194⟩],[⟨0,172⟩],[⟨0,225⟩],[⟨0,303⟩]⟩))
(.angle 18
(.leaf ⟨[⟨0,122⟩],[⟨0,160⟩],[⟨0,246⟩],[⟨0,310⟩]⟩)
(.leaf ⟨[⟨104,247⟩],[⟨0,172⟩],[⟨0,246⟩],[⟨0,301⟩]⟩)))
(.realPart 8
(.angle 22
(.leaf ⟨[⟨0,202⟩],[⟨0,183⟩],[⟨0,223⟩],[⟨0,293⟩]⟩)
(.leaf ⟨[⟨0,208⟩],[⟨0,193⟩],[⟨0,220⟩],[⟨0,283⟩]⟩))
(.realPart 12
(.leaf ⟨[⟨104,239⟩],[⟨0,188⟩],[⟨0,259⟩],[⟨0,295⟩]⟩)
(.leaf ⟨[⟨0,104⟩],[⟨0,189⟩],[⟨0,257⟩],[⟨0,292⟩]⟩))))
(.angle 20
(.leaf ⟨[⟨0,207⟩],[⟨0,146⟩],[⟨0,225⟩],[⟨0,263⟩]⟩)
(.leaf ⟨[⟨0,212⟩],[⟨0,166⟩],[⟨0,222⟩],[⟨0,246⟩]⟩)))
(.angle 20
(.imagPart 4
(.realPart 24
(.leaf ⟨[⟨0,86⟩,⟨223,303⟩],[⟨0,156⟩],[⟨0,233⟩],[⟨0,293⟩]⟩)
(.leaf ⟨[⟨0,81⟩,⟨223,372⟩],[⟨0,150⟩],[⟨0,203⟩],[⟨0,272⟩]⟩))
(.leaf ⟨[⟨0,113⟩,⟨182,312⟩],[⟨0,138⟩],[⟨0,220⟩],[⟨0,253⟩]⟩))
(.imagPart 4
(.realPart 24
(.angle 22
(.leaf ⟨[⟨0,156⟩],[⟨0,182⟩],[⟨0,243⟩],[⟨0,286⟩]⟩)
(.leaf ⟨[⟨0,104⟩,⟨104,208⟩],[⟨0,193⟩],[⟨0,243⟩],[⟨0,278⟩]⟩))
(.realPart 28
(.leaf ⟨[⟨202,370⟩],[⟨0,183⟩],[⟨0,227⟩],[⟨0,274⟩]⟩)
(.leaf ⟨[⟨212,398⟩],[⟨0,180⟩],[⟨0,207⟩],[⟨0,262⟩]⟩)))
(.leaf ⟨[⟨0,163⟩,⟨204,259⟩],[⟨0,158⟩],[⟨0,224⟩],[⟨0,243⟩]⟩))))
(.realPart 16
(.angle 20
(.leaf ⟨[⟨0,260⟩],[⟨0,123⟩],[⟨0,268⟩],[⟨0,231⟩]⟩)
(.leaf ⟨[⟨0,251⟩],[⟨0,140⟩],[⟨0,273⟩],[⟨0,217⟩]⟩))
(.leaf ⟨[⟨0,208⟩,⟨208,324⟩],[⟨0,115⟩],[⟨0,216⟩],[⟨0,202⟩]⟩)))
(.imagPart 8
(.realPart 16
(.imagPart 4
(.angle 28
(.realPart 8
(.leaf ⟨[⟨0,187⟩],[⟨0,203⟩],[⟨0,185⟩],[⟨0,260⟩]⟩)
(.leaf ⟨[⟨0,192⟩],[⟨0,206⟩],[⟨0,221⟩],[⟨0,264⟩]⟩))
(.realPart 8
(.angle 30
(.leaf ⟨[⟨0,220⟩],[⟨0,222⟩],[⟨0,206⟩],[⟨0,252⟩]⟩)
(.leaf ⟨[⟨0,222⟩],[⟨0,230⟩],[⟨0,200⟩],[⟨0,242⟩]⟩))
(.leaf ⟨[⟨0,212⟩],[⟨0,226⟩],[⟨0,208⟩],[⟨0,245⟩]⟩)))
(.angle 28
(.leaf ⟨[⟨0,218⟩],[⟨0,185⟩],[⟨0,217⟩],[⟨0,230⟩]⟩)
(.leaf ⟨[⟨0,224⟩],[⟨0,203⟩],[⟨0,211⟩],[⟨0,213⟩]⟩)))
(.imagPart 4
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,151⟩],[⟨0,203⟩],[⟨0,228⟩],[⟨0,262⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨0,154⟩],[⟨0,207⟩],[⟨0,231⟩],[⟨0,261⟩]⟩)
(.leaf ⟨[⟨0,139⟩,⟨226,373⟩],[⟨0,204⟩],[⟨0,210⟩],[⟨0,252⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,186⟩],[⟨0,224⟩],[⟨0,222⟩],[⟨0,245⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨0,208⟩],[⟨0,231⟩],[⟨0,228⟩],[⟨0,245⟩]⟩)
(.leaf ⟨[⟨0,169⟩],[⟨0,227⟩],[⟨0,213⟩],[⟨0,239⟩]⟩))))
(.angle 28
(.realPart 24
(.leaf ⟨[⟨0,318⟩],[⟨0,193⟩],[⟨0,267⟩],[⟨0,248⟩]⟩)
(.leaf ⟨[⟨0,208⟩],[⟨0,188⟩],[⟨0,228⟩],[⟨0,233⟩]⟩))
(.leaf ⟨[⟨0,204⟩],[⟨0,195⟩],[⟨0,229⟩],[⟨0,219⟩]⟩))))
(.realPart 16
(.realPart 8
(.leaf ⟨[⟨0,214⟩],[⟨0,153⟩],[⟨0,332⟩],[⟨0,193⟩]⟩)
(.leaf ⟨[⟨0,288⟩],[⟨0,167⟩],[⟨0,308⟩],[⟨0,202⟩]⟩))
(.realPart 24
(.leaf ⟨[⟨0,329⟩],[⟨0,165⟩],[⟨0,278⟩],[⟨0,200⟩]⟩)
(.leaf ⟨[⟨0,370⟩],[⟨0,157⟩],[⟨0,215⟩],[⟨0,179⟩]⟩)))))
(.realPart 16
(.angle 24
(.imagPart 24
(.realPart 8
(.leaf ⟨[⟨0,239⟩],[⟨0,66⟩],[⟨0,381⟩],[⟨0,194⟩]⟩)
(.leaf ⟨[⟨0,323⟩],[],[⟨0,353⟩],[⟨0,199⟩]⟩))
(.angle 20
(.imagPart 28
(.leaf ⟨[⟨0,275⟩],[],[⟨0,379⟩],[⟨0,188⟩]⟩)
(.leaf ⟨[⟨0,266⟩],[],[⟨0,397⟩],[⟨0,173⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨0,275⟩],[],[⟨0,388⟩],[⟨0,177⟩]⟩)
(.leaf ⟨[⟨0,270⟩],[],[⟨0,405⟩],[⟨0,162⟩]⟩))))
(.imagPart 24
(.leaf ⟨[⟨0,236⟩],[⟨0,98⟩],[⟨0,350⟩],[⟨0,155⟩]⟩)
(.angle 28
(.leaf ⟨[⟨0,245⟩],[⟨0,57⟩],[⟨0,393⟩],[⟨0,142⟩]⟩)
(.leaf ⟨[⟨0,252⟩],[⟨0,71⟩],[⟨0,395⟩],[⟨0,127⟩]⟩))))
(.angle 24
(.realPart 24
(.imagPart 24
(.leaf ⟨[⟨0,390⟩],[],[⟨0,303⟩],[⟨0,180⟩]⟩)
(.leaf ⟨[⟨0,388⟩],[],[⟨0,323⟩],[⟨0,132⟩]⟩))
(.imagPart 24
(.leaf ⟨[⟨0,442⟩],[],[⟨0,243⟩],[⟨0,151⟩]⟩)
(.leaf ⟨[⟨0,449⟩],[⟨0,56⟩],[⟨0,256⟩],[⟨0,102⟩]⟩)))
(.imagPart 24
(.leaf ⟨[⟨0,369⟩],[⟨0,124⟩],[⟨0,239⟩],[⟨0,126⟩]⟩)
(.realPart 24
(.leaf ⟨[⟨0,387⟩],[⟨0,87⟩],[⟨0,319⟩],[⟨0,102⟩]⟩)
(.leaf ⟨[⟨0,447⟩],[⟨0,95⟩],[⟨0,239⟩],[⟨0,73⟩]⟩)))))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem row023 : Covered 23 834 root :=
  ⟨tree023,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

open Set MeasureTheory EHP EHP.Certificates.QuinticHalf
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro i hlo hhi α θ f r hf hr hb
  have hb' : r ∈ Icc (Real.sin (EHP.Certificates.QuinticQuarter.edge i)) (Real.sin (EHP.Certificates.QuinticQuarter.edge (i+1))) := by simpa [EHP.Certificates.QuinticQuarter.edge] using hb
  have heven (θ h : ℝ) : cubicEvenSlice 5 α f θ h =
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    unfold cubicEvenSlice
    norm_num
    ring
  have row : Covered i (units i) root := by
    interval_cases i
    · exact row020
    · exact row021
    · exact row022
    · exact row023
  have h := row.paired_width (show i < 64 by omega) α θ f r hf hr hb'
  interval_cases i <;> norm_num [EHP.Certificates.QuinticHalf.units, EHP.Certificates.QuinticQuarter.height, quinticPairedWidth, quinticMagnitudeWidth, heven, cubicOddFactor] at h ⊢ <;> exact h
