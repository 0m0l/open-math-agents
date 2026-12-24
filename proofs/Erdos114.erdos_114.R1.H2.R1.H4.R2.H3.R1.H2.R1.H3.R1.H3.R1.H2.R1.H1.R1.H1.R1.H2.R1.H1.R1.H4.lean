import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
# Counting positive samples of the quintic discriminant

I split the parameter box along phase or coefficient coordinates. Within
each subbox, I enclosed the sines by linear interpolation on the phase
grid and computed an integer lower polynomial for each signed column.
A run of samples is certified by checking the lower polynomial on the
entire band from the first sample to the last. The proof adds the
disjoint runs in every column, then transposes the count to give exactly
the sets of angular indices requested in the statement.

The integer interval library, sine table, Taylor estimates, interpolation
lemmas and sextic Bernstein test come from @bigdegenenergy's two proofs
below (Apache-2.0). I adapted the polynomial bound to allow independent
phase intervals and both signs of the height.
https://github.com/lefttosolve2/open-math-agents/blob/6a78196a58c079667349c41918b52ecdc99492a6/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/6a78196a58c079667349c41918b52ecdc99492a6/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/
noncomputable section
open Set MeasureTheory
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
namespace EHP

/-- A one-sided second-derivative bound controls the error of linear
interpolation on the entire interval, not only at sampled points. -/
theorem interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a  ≤  b) (hM : 0  ≤  M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8  ≤ 
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        convert hd using 1 <;> (first | rfl | (simp only [g, id_eq] <;> ring) | ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0  ≤  M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]

def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x|  ≤  A ∧ |f₁ x|  ≤  B ∧ |f₂ x|  ≤  C

theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0  ≤  A ∧ 0  ≤  B ∧ 0  ≤  C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩

theorem hasSecondBounds_sin_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.cos (k * x + b), fun x => -k ^ 2 * Real.sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    convert (Real.hasDerivAt_sin (k * x + b)).comp x (ha x) using 1 <;>
      (first | rfl | (simp only [Function.comp_def] <;> ring) | ring)
  · intro x
    convert ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k using 1 <;>
      (first | rfl | (simp only [Function.comp_def, neg_mul] <;> ring) | ring)
  · intro x
    refine ⟨Real.abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (sq_nonneg k)

theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8  ≤  f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)

theorem interval_lower_bound_from_interpolation (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a  ≤  b) (hE : 0  ≤  E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E  ≤  f ((1 - t) * a + t * b))
    (ha : m  ≤  f a) (hb : m  ≤  f b) :
    ∀ x ∈ Set.Icc a b, m - E  ≤  f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
        (div_le_one hw).mpr (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]

end EHP
end
end
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

/-- Linear interpolation loses at most (b-a)^2/8 in sine.
In the grid units used here this is bounded by 5d^2/16. -/
def loss (l u : ℕ) : ℤ := ((5 * (u-l)^2 + 15) / 16 : ℕ)
def arc (l u : ℕ) : IntSpan :=
  let a := span quarter l
  let b := span quarter u
  ⟨min a.lo b.lo - loss l u, max a.hi b.hi + loss l u⟩

theorem loss_le {l u : ℕ} (h : l ≤ u) :
    65536 * ((angle u - angle l) ^ 2 / 8) ≤ (loss l u : ℝ) := by
  have hd : angle u - angle l = ((u-l:ℕ):ℝ) * Real.pi / 512 := by
    unfold angle
    rw [Nat.cast_sub h]
    ring
  have a : 5*(u-l)^2 ≤ 16*((5*(u-l)^2+15)/16) := by omega
  have b : 5*((u-l:ℕ):ℝ)^2 ≤ 16*(loss l u : ℝ) := by
    unfold loss
    exact_mod_cast a
  have hp : Real.pi ^ 2 ≤ 10 := by
    have hp' := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    norm_num at hp'
    linarith
  rw [hd]
  linarith only [b, mul_le_mul_of_nonneg_left hp (sq_nonneg ((u-l:ℕ):ℝ))]

theorem arc_mem {l u : ℕ} {x : ℝ} (hx : x ∈ Icc (angle l) (angle u)) :
    (arc l u).Contains (65536 * Real.sin x) := by
  have hab := hx.1.trans hx.2
  have h : l ≤ u := by
    have hcast : (l:ℝ) ≤ u := by
      unfold angle at hab
      exact le_of_mul_le_mul_right (by linarith only [hab] : (l:ℝ)*Real.pi ≤ u*Real.pi) Real.pi_pos
    exact_mod_cast hcast
  have L := sin_mem quarter quarter_valid l
  have U := sin_mem quarter quarter_valid u
  have hsin : HasSecondBounds Real.sin 1 1 1 := by
    simpa using hasSecondBounds_sin_affine 1 0
  have hneg : HasSecondBounds (fun t => -Real.sin t) 1 1 1 := by
    simpa using hasSecondBounds_sin_affine (-1) 0
  have lower (f : ℝ → ℝ) (hf : HasSecondBounds f 1 1 1) (m : ℝ)
      (ha : m ≤ 65536 * f (angle l)) (hb : m ≤ 65536 * f (angle u)) :
      m - (loss l u : ℝ) ≤ 65536 * f x := by
    have e := interval_lower_bound_from_interpolation f (angle l) (angle u)
      (1 * (angle u - angle l)^2/8) (m / 65536) hab (by positivity)
      (fun t ht => hf.interpolation _ _ t hab ht)
      (by linarith only [ha]) (by linarith only [hb]) x hx
    linarith only [e,loss_le h]
  let a := span quarter l
  let b := span quarter u
  have low := lower Real.sin hsin (min (a.lo:ℝ) (b.lo:ℝ))
      ((min_le_left ..).trans L.1) ((min_le_right ..).trans U.1)
  have high := lower (fun t => -Real.sin t) hneg (-(max (a.hi:ℝ) (b.hi:ℝ)))
    (by rw [mul_neg]; exact neg_le_neg (L.2.trans (le_max_left ..)))
    (by rw [mul_neg]; exact neg_le_neg (U.2.trans (le_max_right ..)))
  change ((min a.lo b.lo - loss l u:ℤ):ℝ) ≤ _ ∧ _ ≤ ((max a.hi b.hi + loss l u:ℤ):ℝ)
  push_cast
  exact ⟨low, by linarith only [high]⟩

end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

/-- J, S, and K have scale 65536². The remaining factors have scale 65536. -/
def poly (Y X J S K R : IntSpan) : HeightSextic :=
  let M : ℤ := 65536
  let a := 27*M^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let b := 54*M^3*((R.mul Y).mul S).lo
  let c := 27*M^3*S.square.lo-36*M^3*J.square.hi
  let d := 108*M^5*(R.mul X).lo
  let e := 108*M^5*K.lo
  ⟨a*512^6,b*512^5,c*512^4,d*512^3,e*512^2,-108*M^7⟩

noncomputable def value (y x j s k r h : ℝ) : ℝ :=
  (r*y)^2 + 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
    r*(2*h*y*s+4*h^3*x)

set_option maxHeartbeats 2000000 in
theorem poly_lower {Y X J S K R : IntSpan} {y x j s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hj : J.Contains (65536^2*j)) (hs : S.Contains (65536^2*s))
    (hk : K.Contains (65536^2*k)) (hr : R.Contains (65536*r)) (hh : 0 ≤ h) :
    (poly Y X J S K R).value (512*h) ≤
      512^6*(27*65536^7)*value y x j s k r h := by
  let A : ℤ := 27*65536^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let B : ℤ := 54*65536^3*((R.mul Y).mul S).lo
  let C : ℤ := 27*65536^3*S.square.lo-36*65536^3*J.square.hi
  let D : ℤ := 108*65536^5*(R.mul X).lo
  let E : ℤ := 108*65536^5*K.lo
  have ha : (A:ℝ) ≤ 27*65536^7*((r*y)^2+4/27*y*j^3) := by
    dsimp only [A]; push_cast
    linarith only [(IntSpan.square_mem (IntSpan.mul_mem hr hy)).1,
      (IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hb : (B:ℝ) ≤ 27*65536^7*(2*r*y*s) := by
    dsimp only [B]; push_cast
    linarith only [(IntSpan.mul_mem (IntSpan.mul_mem hr hy) hs).1]
  have hc : (C:ℝ) ≤ 27*65536^7*(s^2-4/3*j^2) := by
    dsimp only [C]; push_cast
    linarith only [(IntSpan.square_mem hs).1,(IntSpan.square_mem hj).2]
  have hd : (D:ℝ) ≤ 27*65536^7*(4*r*x) := by
    dsimp only [D]; push_cast
    linarith only [(IntSpan.mul_mem hr hx).1]
  have he : (E:ℝ) ≤ 27*65536^7*(4*k) := by
    dsimp only [E]; push_cast
    linarith only [hk.1]
  change (HeightSextic.mk (A*512^6) (B*512^5) (C*512^4) (D*512^3)
    (E*512^2) (-108*65536^7)).value _ ≤ _
  dsimp only [HeightSextic.value,value]
  push_cast
  linarith only [ha, mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right hd (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right he (pow_nonneg hh 4)]

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  lo : ℕ
  hi : ℕ

def Box.has (B : Box) (α β f : ℝ) : Prop :=
  α ∈ Icc (angle B.a) (angle B.b) ∧ β ∈ Icc (angle B.c) (angle B.d) ∧
  f ∈ Icc (B.lo/65536 : ℝ) (B.hi/65536 : ℝ)

def sextic (B : Box) (i : ℕ) (pos : Bool) : HeightSextic :=
  let n := 2*i + 1
  let F : IntSpan := ⟨B.lo,B.hi⟩
  let R := arc (2*n + B.a + B.c) (2*n + B.b + B.d)
  let Y := arc (5*n + B.a) (5*n + B.b)
  let X := arc (5*n + B.a + 256) (5*n + B.b + 256)
  let J := F.mul (arc (3*n + B.a) (3*n + B.b))
  let S := F.mul (span quarter (2*n))
  let K := F.mul (span quarter (2*n+256))
  poly Y X J S K (bif pos then R else R.neg)

noncomputable def test (α β f θ h : ℝ) : ℝ :=
  Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
  4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
  2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
  h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
  4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) + 4*h^4*f*Real.cos (2*θ)-4*h^6

theorem times_mem {F I : IntSpan} {f x : ℝ} (hf : F.Contains (65536*f))
    (hx : I.Contains (65536*x)) : (F.mul I).Contains (65536^2*(f*x)) := by
  rw [show (65536:ℝ)^2*(f*x) = (65536*f)*(65536*x) by ring]
  exact IntSpan.mul_mem hf hx

set_option maxHeartbeats 2500000 in
theorem column_bound {B : Box} {α β f : ℝ} (hB : B.has α β f) (i : ℕ) (pos : Bool)
    (h : ℝ) (hh : 0 ≤ h) :
    (sextic B i pos).value (512*h) ≤ 512^6*(27*65536^7)*
      test α β f (angle (2*i+1)) (bif pos then h else -h) := by
  let n := 2*i+1
  let θ := angle n
  let F : IntSpan := ⟨B.lo,B.hi⟩
  obtain ⟨ha,hb,hf⟩ := hB
  have hf' : F.Contains (65536*f) := by
    simp only [F,IntSpan.Contains,Int.cast_natCast]
    constructor <;> linarith only [hf.1,hf.2]
  have mul_angle (m : ℕ) : angle (m*n) = m*θ := by
    unfold θ angle
    push_cast
    ring
  have add_angle (m l : ℕ) : angle (m+l) = angle m + angle l := by
    unfold angle; push_cast; ring
  have ht : angle 256 = Real.pi / 2 := by norm_num [angle]; ring
  have H (m : ℕ) : (arc (m*n+B.a) (m*n+B.b)).Contains
      (65536*Real.sin (m*θ+α)) := by
    apply arc_mem
    rw [add_angle, add_angle (m*n) B.b, mul_angle]
    exact ⟨by gcongr; exact ha.1, by gcongr; exact ha.2⟩
  have hY := H 5
  have hJ := times_mem hf' (H 3)
  have hX : (arc (5*n+B.a+256) (5*n+B.b+256)).Contains
      (65536*Real.cos (5*θ+α)) := by
    rw [← Real.sin_add_pi_div_two]
    apply arc_mem
    simp only [add_angle, mul_angle, ht, Nat.cast_ofNat]
    constructor <;> linarith only [ha.1,ha.2]
  have hR : (arc (2*n+B.a+B.c) (2*n+B.b+B.d)).Contains
      (65536*Real.sin (2*θ+α+β)) := by
    apply arc_mem
    simp only [add_angle,mul_angle,Nat.cast_ofNat]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  have hS := times_mem hf' (sin_mem quarter quarter_valid (2*n))
  have hK := times_mem hf' (cos_mem quarter quarter_valid (2*n))
  simp only [mul_angle, Nat.cast_ofNat] at hS hK hY hJ
  cases pos
  · have neg : (arc (2*n+B.a+B.c) (2*n+B.b+B.d)).neg.Contains
        (65536*(-Real.sin (2*θ+α+β))) := by rw [mul_neg]; exact IntSpan.neg_mem hR
    refine (poly_lower hY hX hJ hS hK neg hh).trans_eq ?_
    change _ = 512^6*(27*65536^7)*test α β f θ (-h)
    unfold value test
    ring
  · refine (poly_lower hY hX hJ hS hK hR hh).trans_eq ?_
    change _ = 512^6*(27*65536^7)*test α β f θ h
    unfold value test
    ring
end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

noncomputable def height (j : ℕ) : ℝ := (2*(j:ℝ)+1-448)*(1/256)
def good (α β f : ℝ) (i j : ℕ) : Prop := 0 < test α β f (angle (2*i+1)) (height j)
noncomputable instance (α β f : ℝ) (i j : ℕ) : Decidable (good α β f i j) :=
  inferInstanceAs (Decidable (0 < test α β f (angle (2*i+1)) (height j)))

/-- Bands store indices in the height grid, upper endpoint excluded. -/
def ticks (w : Band) (pos : Bool) : Band :=
  bif pos then ⟨4*(w.lo-224)+2, 4*(w.hi-224)-2⟩
  else ⟨4*(224-w.hi)+2, 4*(224-w.lo)-2⟩
def valid (B : Box) (i : ℕ) (w : Band) : Bool :=
  decide (w.lo+1 < w.hi ∧ w.hi ≤ 448 ∧ (w.hi ≤ 224 ∨ 224 ≤ w.lo)) &&
    (sextic B i (224 ≤ w.lo)).positive (ticks w (224 ≤ w.lo))

theorem valid_good {B : Box} {i j : ℕ} {w : Band} (h : valid B i w = true)
    {α β f : ℝ} (hB : B.has α β f) (hj : j ∈ Finset.Ico w.lo w.hi) : good α β f i j := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu,hb,hs⟩ := of_decide_eq_true h0
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  have aux (pos : Bool) (x : ℝ) (hx : 0 ≤ x) (e : (bif pos then x else -x) = height j)
      (hv : (sextic B i pos).positive (ticks w pos) = true)
      (ht : (ticks w pos).lo < (ticks w pos).hi)
      (hm : 512*x ∈ Icc ((ticks w pos).lo:ℝ) (ticks w pos).hi) : good α β f i j := by
    have z := (HeightSextic.positive_sound ht hv hm).trans_le (column_bound hB i pos x hx)
    rw [e] at z
    exact pos_of_mul_pos_right z (by norm_num)
  rcases hs with hs|hs
  · have neg : ¬ 224 ≤ w.lo := by omega
    simp only [decide_eq_false neg] at h1
    have hh : 0 ≤ -height j := by
      unfold height
      linarith only [show (j:ℝ) ≤ 223 by exact_mod_cast (show j ≤ 223 by omega)]
    refine aux false (-height j) hh (by simp) h1 (by simp [ticks]; omega) ?_
    have hhi : 2 ≤ 4*(224-w.lo) := by omega
    change 512 * -height j ∈ Icc ((↑(4*(224-w.hi)+2:ℕ)):ℝ) ((↑(4*(224-w.lo)-2:ℕ)):ℝ)
    unfold height
    rw [Nat.cast_sub hhi]
    push_cast [Nat.cast_sub hs, Nat.cast_sub (show w.lo ≤ 224 by omega)]
    constructor <;> linarith only [show (w.lo:ℝ) ≤ j by exact_mod_cast hl,
      show (j:ℝ)+1 ≤ w.hi by exact_mod_cast hr]
  · simp only [decide_eq_true hs] at h1
    have hh : 0 ≤ height j := by
      unfold height
      linarith only [show (224:ℝ) ≤ j by exact_mod_cast (hs.trans hl)]
    refine aux true (height j) hh rfl h1 (by simp [ticks]; omega) ?_
    have hhi : 2 ≤ 4*(w.hi-224) := by omega
    change 512 * height j ∈ Icc ((↑(4*(w.lo-224)+2:ℕ)):ℝ) ((↑(4*(w.hi-224)-2:ℕ)):ℝ)
    unfold height
    rw [Nat.cast_sub hhi]
    push_cast [Nat.cast_sub hs, Nat.cast_sub (show 224 ≤ w.hi by omega)]
    constructor <;> linarith only [show (w.lo:ℝ) ≤ j by exact_mod_cast hl,
      show (j:ℝ)+1 ≤ w.hi by exact_mod_cast hr]

def bandsOK (B : Box) (i : ℕ) : List Band → ℕ → Bool
  | [], _ => true
  | w :: ws, m => decide (m ≤ w.lo) && valid B i w && bandsOK B i ws w.hi

def size : List Band → ℕ
  | [] => 0
  | w :: ws => w.hi-w.lo + size ws

theorem sizes {B : Box} (i : ℕ) {α β f : ℝ} (hB : B.has α β f)
    (ws : List Band) (m : ℕ) (h : bandsOK B i ws m = true) :
    size ws ≤ ((Finset.Ico m 448).filter (good α β f i)).card := by
  induction ws generalizing m with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    simp only [bandsOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have hv := h.1.2
    have bound := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1).2.1
    let L := Finset.Ico w.lo w.hi
    let R := (Finset.Ico w.hi 448).filter (good α β f i)
    have dis : Disjoint L R := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact (Finset.mem_Ico.mp hx).2.not_ge (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
    have sub : L ∪ R ⊆ (Finset.Ico m 448).filter (good α β f i) := by
      intro j hj
      rcases Finset.mem_union.mp hj with hl|hr
      · obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1.1.trans h0,h1.trans_le bound⟩,
          valid_good hv hB hl⟩
      · obtain ⟨hj,goodj⟩ := Finset.mem_filter.mp hr
        obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hj
        have ha := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := h.1.1; omega,h1⟩,goodj⟩
    have card : L.card = w.hi-w.lo := Nat.card_Ico _ _
    rw [size,← card]
    exact (Nat.add_le_add_left (ih w.hi h.2) _).trans
      ((Finset.card_union_of_disjoint dis).symm.le.trans (Finset.card_le_card sub))

def blockOK (B : Box) : List (List Band) → ℕ → Bool
  | [], _ => true
  | ws :: rest, i => bandsOK B i ws 0 && blockOK B rest (i+1)

def total : List (List Band) → ℕ
  | [] => 0
  | ws :: rest => size ws + total rest

noncomputable def count (α β f : ℝ) (i : ℕ) : ℕ :=
  ((Finset.range 448).filter (good α β f i)).card

def Segment (B : Box) (i j u : ℕ) : Prop :=
  ∀ α β f, B.has α β f → u ≤ ∑ k ∈ Finset.Ico i j, count α β f k

theorem Segment.checked {B : Box} {i j u : ℕ} (cols : List (List Band))
    (ok : blockOK B cols i = true) (stop : i+cols.length = j) (units : total cols = u) :
    Segment B i j u := by
  subst j u
  intro α β f hB
  induction cols generalizing i with
  | nil => simp [total]
  | cons ws cols ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    have c := sizes i hB ws 0 ha
    rw [Nat.Ico_zero_eq_range] at c
    rw [total,List.length_cons, show i + (cols.length+1) = i+1+cols.length by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show i < i+1+cols.length by omega)]
    exact Nat.add_le_add c (ih hb)

theorem Segment.join {B : Box} {i j k u v : ℕ} (a : Segment B i j u) (b : Segment B j k v)
    (h : i ≤ j) (e : j ≤ k) : Segment B i k (u+v) := by
  intro α β f hf
  rw [← Finset.sum_Ico_consecutive _ h e]
  exact Nat.add_le_add (a _ _ _ hf) (b _ _ _ hf)
end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open Set QuinticPaired QuinticSineGrid

/-- Little-endian nine-bit band endpoints and a four-bit count per column. -/
def readBands : ℕ → ℕ → List Band :=
  Nat.rec (motive := fun _ => ℕ → List Band) (fun _ => [])
    (fun _ more n =>
      ⟨Nat.land n 511, Nat.land (Nat.shiftRight n 9) 511⟩ :: more (Nat.shiftRight n 18))

def readColumns : ℕ → ℕ → List (List Band) :=
  Nat.rec (motive := fun _ => ℕ → List (List Band)) (fun _ => [])
    (fun _ more n =>
      let len := Nat.land n 15
      let tail := Nat.shiftRight n 4
      readBands len tail :: more (Nat.shiftRight tail (Nat.mul len 18)))

def Covered (B : Box) : Prop :=
  ∀ α β f, B.has α β f → 25992 ≤ ∑ i ∈ Finset.range 256, count α β f i

theorem finish {B : Box} {u : ℕ} (h : Segment B 0 256 u) (hu : 25992 ≤ u) : Covered B := by
  intro α β f hf
  rw [Finset.range_eq_Ico]
  exact hu.trans (h _ _ _ hf)

theorem cutA {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,m,c,d,e,g⟩) (r : Covered ⟨m,b,c,d,e,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total α (angle m) with h|h
  · exact l α β f ⟨⟨ha.1,h⟩,hb,hf⟩
  · exact r α β f ⟨⟨h,ha.2⟩,hb,hf⟩

theorem cutB {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,b,c,m,e,g⟩) (r : Covered ⟨a,b,m,d,e,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total β (angle m) with h|h
  · exact l α β f ⟨ha,⟨hb.1,h⟩,hf⟩
  · exact r α β f ⟨ha,⟨h,hb.2⟩,hf⟩

theorem cutF {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,b,c,d,e,m⟩) (r : Covered ⟨a,b,c,d,m,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total f ((m:ℝ)/65536) with h|h
  · exact l α β f ⟨ha,hb,⟨hf.1,h⟩⟩
  · exact r α β f ⟨ha,hb,⟨h,hf.2⟩⟩

theorem transpose {B : Box} (h : Covered B) {α β f : ℝ} (hf : B.has α β f) :
    ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j, 0 < test α β f ((2*(i:ℝ)+1)*(Real.pi/512)) (height j)) ∧
        25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  let cells (j : ℕ) := (Finset.range 256).filter fun i => good α β f i j
  refine ⟨cells, fun j _ => Finset.filter_subset .., ?_, ?_⟩
  · intro j _ i hi
    have g := (Finset.mem_filter.mp hi).2
    rw [show (2*(i:ℝ)+1)*(Real.pi/512) = angle (2*i+1) by unfold angle; push_cast; ring]
    exact g
  · refine (h α β f hf).trans_eq ?_
    simp only [count,cells,Finset.card_filter]
    exact Finset.sum_comm
end EHP.Certificates.Pixel

namespace EHP.Certificates.Pixel
def b0 : Box := ⟨16,24,128,160,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13000 :=
  Segment.checked (readColumns 128 0x200e0703009fae0703009f2e0703049eae07030c9e2e0703149d8e0703209cce0703309bcd410000000000000000000074b81c0dd278381c0db27ab81c0da27cb81c0da27eb81c0db280381c0dc281b81c0dd282b81c0dd283381c0de283b81c0de2833b5cae0280bf5c4e020063ac059ea816b2885b69e1702685c09617024c5c08f1702305c089171381c086271381c083271b81c081271b81c07f271b81c07d272381c07b272381c079272381c077272381c075271b81c073271b81c072271b81c070271381c06f2701b85c06c16f9ac5bc6a16e1a45b26816b9a05a86716899859a661641945866515e99456e64175381c0dd57994dece07035d4e6637fb81c0d45019ce0ce0703453469386381c0ce4a9a8e26e07032d206d38c381c0c8451bce3ce0703150a73391b81c0c2294b81c0bf297381c0bb299b81c0b829c381c0b429eb81c0b12a0b81c0ad2a3381c0a92a5381c0a52a7b81c0a12a9b81c09c2abb81c0992adb81c0952afb81c0922b1381c0902b3381c08f2b4b81c08e2b6381c08e2b7b81c08f2b9381c0912ba381c0932bbb81c0952bcb81c0972bdb81c0992beb81c09b2bfb81c09e2c0b81c0a02c1381c0a32c2381c0a52c2b81c0a82c3b81c0aa2c4381c0ad2c4b81c0b02c5381c0b32c5381c0b62c5b81c0ba2c5b81c0bd2c6381c0c12c6381c0c52c6381c0c92c6381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13502 :=
  Segment.checked (readColumns 128 0x1d8e0700d09c4e06d8d09c035174381c035276b81c036278b81c03727a381c03827b381c03927c381c03b27cb81c03c27d381c03e27db81c03f27db81c04127db81c04327db81c04527d381c04727d381c04927cb81c04c27cb81c04e27c381c05127c381c05327bb81c05627bb81c05927bb81c05c27b381c06027b381c06327bb81c06727bb81c06b27c381c07027c381c07727cb81c07e27d381c08727e381c09227eb81c09c27fb81c0a3280381c0a8281381c0ad281b81c0b0282b81c0b3283381c0b6283b81c0b8283b81c0ba283b81c0bc283b81c0bf283b81c0c1283381c0c3282381c0c5281381c0c727fb81c0ca27e381c0cd27c381c0d0279381c0d4274b81c0db200000502685648c15e218588811651f85a07b16b1e05b67616f9d45c4e0701cc9cae0701c89d0e0701c49d4e0701c49dae0701c09dee0701c09e4e0701c09e8e0701c09eee0701c09f2e0701c49f6e0701c89fce0701c8a00e0701d0a04e0701d4a06e0701dca0ae0701e0a0ee0701e8a10e0701f0a12e0701fca14e070204a16e07020ca18e070218a1ae070224a1ae070230a1ae07023ca18e07024ca16e070258a14e070268a0ee07027ca06e07028c9fce0702a09f2e0702b49e8e0702cc9dee0702e4a3d0f75381c0c0391421cce070320e490171381c0d43933e064af0192b94648e0191b81c0db291381c0d8290b81c0d5290381c0d328fb81c0d028f381c0ce28eb81c0cc28db81c0ca28d381c0c828c381c0c728bb81c0c528ab81c0c4289b81c0c3288b81c0c2287b81c0c1286b81c0c1285b81c0c0284381c0c0283381c0c0281b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨24,32,128,160,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 12989 :=
  Segment.checked (readColumns 128 0x82381c0bd280b81c0bd27f381c0bd27d381c0be27bb81c0bf279381c0c1277381c0c4274b81c0c7271b81c0cb20000000000000000000075b81c0dc279381c0da27bb81c0da27db81c0da27fb81c0db281381c0dc282b81c0dc284381c0dd285381c0de285b81c0de2863d9ece02863bdc6e02853e440190aa167a905ac9e16da685be961702485c08f1702305c0891702185c4e07020c9c4e0702009c4e0701f89c6e0701f09c6e0701e89c6e0701e09c6e0701dc9c6e0701d49c6e0701cc9c4e0701c49c4e0701c09c06f1701b45c06c16f1ac5ba6a16d9a45b06816b19c5a667168198598651639945846515e19056c64176b81c0db56994df0e07035d4a66380381c0d34f99ce0ee0703453269386b81c0ce4a1a8e26e07032d1e6d38cb81c0c8449bce3ce0703150873392381c0c2294b81c0be297381c0bb299b81c0b829c381c0b429eb81c0b02a0b81c0ac2a3381c0a82a5381c0a42a7b81c0a02a9b81c09c2abb81c0982adb81c0952afb81c0922b1381c0902b3381c08e2b4b81c08e2b6381c08d2b7b81c08e2b9381c08f2ba381c0912bbb81c0932bcb81c0962bdb81c0982beb81c09a2bfb81c09c2c0b81c09f2c1b81c0a12c2381c0a42c3381c0a72c3b81c0aa2c4381c0ac2c4b81c0af2c5381c0b32c5b81c0b62c5b81c0b92c6381c0bd2c6381c0c12c6381c0c52c6b81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13529 :=
  Segment.checked (readColumns 128 0x78b81c034275b81c0b55aa29143446d0d05c034174b81c035277381c036278b81c03727a381c03827bb81c03927cb81c03a27d381c03c27db81c03d27db81c03f27e381c04027e381c04227db81c04427db81c04627d381c04927d381c04b27cb81c04d27cb81c05027c381c05327c381c05527bb81c05827bb81c05c27bb81c05f27b381c06227bb81c06627bb81c06a27bb81c06f27c381c07527c381c07c27cb81c08427d381c08e27e381c09727eb81c09f27fb81c0a5280381c0aa281381c0ae281b81c0b1282381c0b4282b81c0b7283381c0b9283381c0bb283381c0be282b81c0c0282b81c0c2281b81c0c5280b81c0c727f381c0ca27db81c0cd27bb81c0d0278b81c0d4272b81c0dd200000054a5856c8c16021858e821669fc5a67c16c1e85ba781701d85c8e0701d49cce0701d09d2e0701cc9d8e0701cc9dce0701c89e2e0701c89e6e0701c89ece0701cc9f0e0701cc9f4e0701d09fae0701d09fee0701d8a02e0701dca04e0701e4a08e0701e8a0ce0701f0a0ee0701f8a10e070200a12e07020ca14e070214a16e070220a18e07022ca18e070238a18e070244a16e070250a16e070260a12e070270a0ee070280a06e0702949fce0702a49f0e0702b89e6e0702d09dce0702e8a3f0c74b81c0c2391419cae070328e4aff7035ca4cf6192bb464ae2192381c0dd291b81c0da291381c0d6290b81c0d4290381c0d128fb81c0ce28f381c0cc28eb81c0ca28e381c0c828d381c0c628cb81c0c528bb81c0c328ab81c0c228a381c0c1289381c0c0288381c0bf286b81c0be285b81c0bd284b81c0bd283381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨16,24,128,160,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 12852 :=
  Segment.checked (readColumns 128 0x79b81c0cc277381c0ce274381c0d22000000000000000000000000075381c0dc278b81c0da27bb81c0d927db81c0d927fb81c0da281381c0db283381c0dc284381c0dc285381c0dd286381c0de286bd9eceb75b81c0de4863d1c4e02853fc586b1165aa05a2a316ba785b8991702545c09217023c5c08b1702205c085171381c082271381c080271381c07e271381c07c271381c07a271381c078271381c076271381c074271381c073271381c0712701bc5c06e1701b45bc6c16e9a85b66916c9a45ae6816a99c5a466167998598651641945866515f190570641599905d4e070371546537bb81c0d651198e00e07034d3668383b81c0d04a1a8e1ce0703351c6c38a381c0ca439c0e34e07031cfc76390381c0c4292b81c0c1295b81c0be298381c0bb29ab81c0b829d381c0b529fb81c0b22a2381c0af2a4381c0ac2a6b81c0a92a9381c0a52ab381c0a22ad381c09f2af381c09c2b1381c09a2b3381c0972b4b81c0952b6b81c0942b8381c0932b9b81c0942bb381c0952bc381c0972bdb81c0982beb81c09a2bfb81c09c2c0b81c09e2c1b81c0a02c2b81c0a22c3b81c0a52c4381c0a72c5381c0a92c5b81c0ac2c6381c0af2c6b81c0b12c7381c0b42c7b81c0b72c8381c0ba2c8381c0be2c8b81c0c12c8b81c0c52c8b81c0ca2c8b81c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13311 :=
  Segment.checked (readColumns 128 0x1d8e070221102f371381b42f2700c05d0e0700c09dae0700c49e2e0700c89e6e0700cc9ece0700d09eee0700d49f0e0700dc9f2e0700e09f4e0700e89f4e0700f09f4e0700f89f4e0701009f2e0701089f2e0701109f2e0701189f0e0701249f0e07012c9f0e0701389f0e0701449f0e0701509f0e07015c9f0e0701689f0e0701789f2e0701889f4e0701989f6e0701ac9f8e0701c49fae0701e49fce070204a00e070230a02e070258a06e070278a0ae07028ca0ce0702a0a10e0702aca12e0702b8a14e0702c4a16e0702d0a16e0702d8a16e0702e4a16e0702eca14e0702f4a12e0702fca0ee070308a0ae070310a04e07031c9fce0703289f4e0703389e8e0703489d4e0703688000001509015a21c57a811621f45967a1681dc5ac7516d1d05be72171381c071272b81c070274381c06f275381c06f276b81c06e277b81c06e279381c06e27a381c06f27b381c06f27cb81c07027db81c07027eb81c07227fb81c073280b81c075281381c076281b81c078282b81c07a283381c07d283b81c07f284381c081284381c084284381c087284381c08a284381c08d283b81c091283381c095282381c099280b81c09d27f381c0a127d381c0a627b381c0ac279381c0b1277381c0b8275381c0bf273381c0c828e41dc4e07034ce3efc18f3d463aeb18e38c638e018db81c0dc28d381c0d928cb81c0d728c381c0d528b381c0d328ab81c0d1289b81c0cf289381c0ce288381c0cd287381c0cc286381c0cb285381c0ca284381c0ca282b81c0c9281b81c0c9280381c0c927eb81c0ca27d381c0ca27bb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨24,32,128,160,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12814 :=
  Segment.checked (readColumns 128 0x7c381c0c727ab81c0c8278b81c0ca276381c0cc272b81c0d1200000000000000000000000076381c0db279b81c0d927cb81c0d927eb81c0d9280b81c0da282b81c0db284381c0dc285b81c0dc286b81c0dd287b81c0de288be1f0e070378e24eb72380a24f4188bf4588ab165a905a29e16ba645b89516fa445c08e17022c5c0881702145c0821701fc5c07d171381c07b271381c079271381c077271381c075271381c0742701c85c0701701bc5c06e16f9b05ba6b16e1a85b46916c1a05ac6716a19c5a266167194596651639905846415e99056e641589905dae07036d526537cb81c0d650998e02e0703493468384381c0cf499a8e1ee0703311a6c38ab81c0c9431c0e36e07031cf877390381c0c4293381c0c1295b81c0be298381c0bb29ab81c0b829d381c0b529fb81c0b22a2381c0af2a4b81c0ab2a6b81c0a82a9381c0a52ab381c0a22ad381c09f2af381c09c2b1381c0992b3381c0972b4b81c0952b6b81c0932b8381c0932b9b81c0932bb381c0932bc381c0952bdb81c0972beb81c0992bfb81c09b2c1381c09d2c2381c09f2c2b81c0a12c3b81c0a32c4b81c0a62c5381c0a82c5b81c0ab2c6b81c0ae2c7381c0b02c7b81c0b32c7b81c0b72c8381c0ba2c8b81c0bd2c8b81c0c12c8b81c0c52c8b81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13357 :=
  Segment.checked (readColumns 128 0x1e2e07021d0e2e375b81c0b45a221102f46c8bc5c02f174381c030276b81c031278b81c03227a381c03327b381c03427c381c03527cb81c03627d381c03827d381c03927d381c03b27d381c03d27d381c03f27d381c04127cb81c04327cb81c04627cb81c04827c381c04b27c381c04d27c381c05027c381c05327c381c05627c381c05a27c381c05d27cb81c06127cb81c06527d381c06a27db81c07027e381c07727eb81c07f27f381c088280381c091280b81c09a281b81c0a0282b81c0a5283381c0a9283b81c0ac284381c0b0284b81c0b2285381c0b5285381c0b7284b81c0ba284b81c0bc284381c0bf283381c0c1282381c0c4280b81c0c727eb81c0ca27c381c0ce279381c0d3272b81c0dd2000000056a3c5708716020858e7f1671f05a67916c1dc5ba751701d05c8e0701cc9cce0701c89d2e0701c49d8e0701c49dce0701c49e2e0701c49e6e0701c49eae0701c49f0e0701c89f4e0701cc9f8e0701d09fce0701d49fee0701dca02e0701e0a04e0701e8a08e0701f0a0ae0701f8a0ce070204a0ee07020ca0ee070218a10e070224a0ee070230a0ee07023ca0ce07024ca0ae070258a06e070268a00e07027c9fae07028c9f2e0702a09eae0702b49e2e0702cc9dae0702e49d2e070304a2f0f72b81c0ca38ec0dc0d728fbe863cf218f39c63ae018e381c0dd28db81c0da28d381c0d728cb81c0d528c381c0d328bb81c0d128b381c0cf28a381c0cd289b81c0cc288b81c0cb287b81c0c9286b81c0c8285b81c0c8284b81c0c7283381c0c7282381c0c6280b81c0c627fb81c0c627e381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨16,24,160,176,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13810 :=
  Segment.checked (readColumns 128 0x86381c0b5284b81c0b4283b81c0b4282381c0b4280b81c0b527f381c0b527db81c0b627bb81c0b727a381c0b8278b81c0ba276b81c0bb274b81c0bd272b81c0c027030c5b8c81000000000000075381c0dd279b81c0db27d381c0da280381c0d9282b81c0d9284b81c0da286b81c0da288381c0db28a381c0db28bb81c0dc28cb81c0dd28e381c0de28f380640e0190b80644e0191b8c646e961a98a46ef65280a42f668270a3eff6b260a2f0b6d2509b69116e2385ba8b16f2245be8616fa105c0821702005c07e1701f05c07b16f9e45be7716f1d85ba7416e1cc5b67216d1c05b06f16b1b85a86d1691b059e6c1661ac5926a1621a857e6915d1a456a69175381c0dc569a4dece07035d4a6a37f381c0d34f9ace0ce070341326c386381c0cd4a1b8e24e07032d1c7038c381c0c8449cce3ce0703150279391b81c0c2294b81c0bf297381c0bc299b81c0b829bb81c0b529e381c0b22a0b81c0ae2a2b81c0aa2a5381c0a62a7381c0a32a9381c09f2ab381c09b2ad381c0982af381c0952b1381c0932b2b81c0912b4b81c0902b6381c08f2b7b81c0902b9381c0912ba381c0912bbb81c0922bcb81c0932be381c0952bf381c0962c0381c0992c1381c09b2c2381c09d2c2b81c0a02c3b81c0a32c4381c0a62c5381c0a82c5b81c0ac2c6381c0af2c6b81c0b22c6b81c0b62c7381c0ba2c7b81c0be2c7b81c0c22c7b81c0c72c7b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 14122 :=
  Segment.checked (readColumns 128 0x1dae0700c49c4e06d8c49c031174b81c032278381c03227a381c03327c381c03427e381c03527f381c036280b81c037281b81c039282381c03a282b81c03c283381c03e283b81c040283b81c042283b81c044283b81c046283381c048283381c04b282b81c04d282b81c050282381c053281b81c056281381c059281381c05c280b81c05f280b81c063280381c067280381c06c27fb81c07127fb81c07627fb81c07b27fb81c08127fb81c088280381c08e280381c094280b81c09a280b81c0a0281381c0a4281b81c0a9281b81c0ac282381c0b0282381c0b3282381c0b6281b81c0b9281381c0bd280b81c0c027f381c0c427e381c0c827c381c0cc279381c0d1274b81c0d92000000053a6456c8d15fa1c58e831669fc5a67d16c1ec5ba791701dc5c8e0701d89cee0701d49d4e0701d09dae0701d09e0e0701cc9e4e0701cc9eae0701cc9eee0701d09f4e0701d09f8e0701d49fee0701d8a00e0701dca04e0701e0a08e0701e8a0ce0701f0a0ee0701f8a10e070200a12e070208a14e070210a16e07021ca18e070228a18e070234a18e070240a16e07024ca14e07025ca10e07026ca0ce07027ca04e07028c9fae0702a09f0e0702b49e6e0702cc9dee0702e4a371175381c0c0390425cce070320e470271381c0d4392be064af0192b94648e0192381c0db292381c0d7292381c0d4291b81c0d1291381c0ce291381c0cb290b81c0c9290381c0c728fb81c0c528f381c0c328e381c0c128db81c0bf28d381c0bd28c381c0bc28bb81c0bb28ab81c0b9289b81c0b8288b81c0b7288381c0b6287381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨16,24,176,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13602 :=
  Segment.checked (readColumns 128 0x21ee0702c8a1ae0702c4a16e0702c0a10e0702c0a0ae0702c0a06e0702c0a00e0702c49fae0702c49f4e0702c89eee0702c89e8e0702cc9e2e0702d49dae0702d89d4e0702dc9cee0702e49c6e0702f09c0be16db085a6c9100000000075b81c0dd27a381c0db27db81c0da280b81c0d9283381c0d9285b81c0d9287b81c0d9289b81c0d928bb81c0d928d381c0da28eb81c0da28fb81c0db291381c0dc292381c0dd293381c0dd293b81c0de294b80654e0195380656e11953956ca92953ad80a12943cd8e9b292bed9897290415a0942692405a68e16a2305aa8916aa1c5ac8516b20c5ac8216b2005ac7e16a9f05aa7b16a1e45a6781691dc5a2761679d459c741661cc592721631c45867015f9c05746f15b1bc5626e174b81c0dc549bcdeae07035d447037f381c0d34d9c4e0ae0703412873385b81c0ce471d8e22e07032d0a7b38bb81c0c828e381c0c6291381c0c3293b81c0c0296381c0bd298b81c0bb29b381c0b829d381c0b429fb81c0b12a2381c0ae2a4381c0ab2a6b81c0a72a8b81c0a42aab81c0a02acb81c09d2aeb81c09a2b0b81c0982b2381c0962b4381c0942b5b81c0932b7381c0932b8b81c0932ba381c0942bbb81c0942bcb81c0952be381c0962bf381c0982c0381c0992c1381c09b2c2381c09d2c3381c09f2c3b81c0a12c4b81c0a42c5381c0a72c5b81c0aa2c6b81c0ae2c6b81c0b12c7381c0b52c7b81c0b92c8381c0bd2c8381c0c22c8381c0c72c8b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13926 :=
  Segment.checked (readColumns 128 0x1dae0700bc9c6e06d8bc9c030175381c030278381c03127ab81c03127cb81c03227eb81c033280381c034281b81c036282b81c037283b81c038284381c03a285381c03c285381c03d285b81c03f285b81c041285b81c044285b81c046285b81c048285381c04b285381c04e284b81c050284381c053283b81c056283381c059282b81c05d282b81c060282381c064281b81c068281381c06d280b81c072280381c077280381c07c280381c08127fb81c08727fb81c08d27fb81c09327fb81c09827fb81c09d27fb81c0a2280381c0a7280381c0ab280381c0af280381c0b227fb81c0b627f381c0b927eb81c0bd27db81c0c127cb81c0c527b381c0ca278b81c0cf274381c0d8200000000053a7857090160a2859286167a085aa8016d1f45be7c171381c07a272b81c079274381c078275b81c078277381c077278381c077279b81c07727ab81c07727c381c07827d381c07927e381c07a27eb81c07b27fb81c07c280b81c07e281381c080281b81c082282381c084282b81c086283381c088283b81c08b283b81c08e283381c091283381c094282b81c098281b81c09c280b81c0a027f381c0a427d381c0a927b381c0ae279381c0b3277381c0b9275381c0c028e431cce070324e410371381c0d4391be4646f1191b98646e0191b81c0db291b81c0d8291b81c0d4291381c0d1291381c0ce291381c0cb290b81c0c8290b81c0c6290381c0c428fb81c0c228f381c0c028eb81c0be28e381c0bc28d381c0ba28cb81c0b928bb81c0b728b381c0b628a381c0b5289b81c0b3288b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨24,32,160,176,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13848 :=
  Segment.checked (readColumns 128 0x87381c0b3286381c0b3284b81c0b2283b81c0b2282381c0b2280b81c0b327f381c0b327db81c0b427c381c0b527a381c0b6278b81c0b7277381c0b9275381c0ba273381c0bd271b81c0bf26f30c5aec9100000000000076b81c0dc27ab81c0da27e381c0d9280b81c0d9283381c0d9285b81c0d9287b81c0da289381c0da28b381c0db28cb81c0dc28db81c0dc28f381c0dd290381c0de291380648e0192b8064ce0193b8d72aa293ba586a22933c1949c292bdda0982913fdaa9428e429b29126d2385b68b16e2205ba8616ea105bc8216f2005bc7e16f1f05bc7a16f1e45ba7716e9d45b87416d9cc5b47116c1c05ae6f16a9b85a66d1689b059c6b1659ac58e6a1619a857c6915c9a456669176b81c0db559a4deee070359486a380381c0d34f1ace0ee070341306d386b81c0cd499b8e26e0703291a7138cb81c0c7441d0e3ce070310fe7a391b81c0c1294b81c0be297381c0bb299b81c0b829bb81c0b529e381c0b12a0b81c0ad2a2b81c0aa2a5381c0a62a7381c0a22a9381c09e2ab381c09a2ad381c0972af381c0942b1381c0922b2b81c0912b4b81c0902b6381c08f2b7b81c0902b9381c0902ba381c0912bbb81c0922bd381c0932be381c0952bf381c0962c0381c0982c1381c09a2c2381c09d2c3381c09f2c3b81c0a22c4b81c0a52c5381c0a82c5b81c0ab2c6381c0ae2c6b81c0b22c7381c0b62c7381c0ba2c7b81c0be2c7b81c0c22c8381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 14108 :=
  Segment.checked (readColumns 128 0x79b81c030275b81c0b45a221103046d0c05c4e0700c49d4e0700c49e0e0700c89eae0700cc9f2e0700d09f8e0700d49fee0700d8a02e0700dca06e0700e0a0ae0700e8a0ce0700f0a0ee0700f4a0ee0700fca10e070104a10e07010ca0ee070118a0ee070120a0ce070128a0ce070134a0ae070140a08e070148a08e070154a06e070160a04e070170a02e07017ca02e07018ca00e07019ca00e0701ac9fee0701c09fee0701d49fee0701e89fee0702009fee0702189fee0702309fee070248a00e070260a00e070278a02e07028ca02e07029ca04e0702aca04e0702bca04e0702c8a04e0702d4a04e0702e4a02e0702f09fee0703009fae07030c9f4e07031c9ece0703309e2e0703489cae0703708000000015a9715d238586881652105a08116b1f85b67c1701e85c6e0701e49cce0701e09d2e0701dc9d8e0701d89dce0701d89e2e0701d89e8e0701d89ece0701d89f2e0701d89f6e0701dc9fae0701e09fee0701e4a02e0701e8a06e0701f0a08e0701f8a0ce0701fca0ee070204a10e070210a12e070218a14e070224a16e07022ca16e070238a16e070244a14e070254a12e070260a10e070270a0ae070280a02e0702949f8e0702a89eee0702bc9e4e0702d09dce0702eca390e74b81c0c2390c1dcae07032ce46ff7035ca4af61923b4648e2192381c0dd292381c0d9292381c0d6291b81c0d2291b81c0cf291381c0cc291381c0ca290b81c0c7290381c0c528fb81c0c328f381c0c128e381c0bf28db81c0bd28d381c0bc28c381c0ba28bb81c0b928ab81c0b7289b81c0b6289381c0b5288381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨24,32,176,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13613 :=
  Segment.checked (readColumns 128 0x88b81c0b1287b81c0b0286b81c0af285381c0af284381c0ae282b81c0ae281b81c0ae280381c0af27eb81c0af27d381c0b027bb81c0b027a381c0b1278b81c0b2277381c0b3275381c0b5273b81c0b7272381c0b92702ec5b8bf16b3104000000001dae0703749ece0703689fae070364a06e070364a10e070360a1ae070360a22e070360a2ae070360a30e070364a38e070364a3ee070368a42e070368a48e07036ca4ce070370a50e070374a54e070374a56e070378a58e0196b8065ce019738465ce65c290a5aec60274a56f363260a52fb65a50a4706672449a28e1692305a689169a1c5a68516a20c5a88216a2005a87e1699f05a67b1691e45a4781689dc59e761671d4598741651cc590721629c45827015e9c05726f15a9bc55e6e176381c0db541bcdeee070359407037fb81c0d34c9c8e0ce0703412674386381c0cd461dce24e07032d047d38bb81c0c828eb81c0c5291381c0c3293b81c0c0296381c0bd298b81c0ba29b381c0b729d381c0b429fb81c0b12a2381c0ae2a4381c0aa2a6b81c0a72a8b81c0a32aab81c0a02acb81c09d2aeb81c09a2b0b81c0972b2381c0952b4381c0942b5b81c0932b7381c0932b8b81c0932ba381c0942bbb81c0942bcb81c0952be381c0962bf381c0982c0381c0992c1381c09b2c2381c09d2c3381c09f2c4381c0a12c4b81c0a42c5381c0a72c6381c0aa2c6b81c0ad2c7381c0b12c7381c0b52c7b81c0b92c8381c0bd2c8381c0c22c8b81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13878 :=
  Segment.checked (readColumns 128 0x79b81c02f276381c088440bcdb42f171381c030275b81c030278b81c03027b381c03127d381c03227eb81c033280381c034281b81c035282b81c037283b81c038284b81c03a285381c03b285b81c03d286381c03f286381c041286381c043286381c046285b81c048285b81c04b285381c04d284b81c050284b81c053284381c056283b81c059283381c05c282b81c060282381c064281b81c068281381c06c280b81c071280381c076280381c07b27fb81c08027fb81c08627fb81c08c27fb81c09127f381c09727f381c09c27fb81c0a127fb81c0a527fb81c0aa27fb81c0ae27f381c0b127f381c0b527eb81c0b927e381c0bd27d381c0c127c381c0c527a381c0ca277b81c0d0272381c0dc2000000000056a705769116222c598871692105ae8116e9fc5c07e172381c07c273b81c07b274b81c07a276381c07a277b81c07a278b81c07927a381c07a27b381c07a27c381c07b27d381c07c27e381c07d27f381c07e280381c080280b81c082281381c083281b81c086282381c088282b81c08a283381c08d283381c090283381c093282b81c096282381c09a281381c09d280381c0a127eb81c0a627cb81c0aa27ab81c0af278b81c0b5276b81c0bb274b81c0c228ec25cae07032ce41007035ca44f71913b8644e3191381c0de291381c0da291381c0d6291381c0d3291381c0d0291381c0cd290b81c0ca290b81c0c7290381c0c5290381c0c228fb81c0c028f381c0be28eb81c0bc28db81c0ba28d381c0b928cb81c0b728bb81c0b628b381c0b428a381c0b3289b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨16,24,160,176,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13530 :=
  Segment.checked (readColumns 128 0x206e0702f4a00e0702f49fae0702f49f4e0702f89eee0702fc9e6e0703009dee0703089d6e0703109cee0703189c4e0703289b4d110000000000000000075b81c0dc27a381c0da27db81c0d9280b81c0d9283381c0d9285b81c0d9287b81c0da289b81c0da28b381c0db28cb81c0dc28e381c0dd28fb81c0de290b80646e0192b8064ce0193b8d80a52943a18e9f2943b99a9a293bd1a497292bedac9329140db49028d441b68d26e2285b88816ea145ba8316ea045bc7f16e9f45ba7b16e9e45b87816e1d85b67516d1cc5b27216c1c45ae7016a9bc5a86e1691b45a06c1669ac5946b1639a85866a15f9a45746915a9a456069175381c0dc541a4deee070359406a380381c0d24c9b0e0ee07033d266e387381c0cc461c4e28e0703250a7538d381c0c6290381c0c4292b81c0c1295b81c0be298381c0bb29ab81c0b829d381c0b629fb81c0b32a1b81c0b02a4381c0ad2a6b81c0aa2a8b81c0a72aab81c0a42acb81c0a12af381c09e2b0b81c09c2b2b81c0992b4b81c0972b6381c0962b8381c0952b9b81c0952bb381c0952bc381c0952bdb81c0962bf381c0972c0381c0982c1381c0992c2381c09b2c3381c09d2c4381c09f2c5381c0a22c5b81c0a42c6b81c0a72c7381c0aa2c7b81c0ad2c8b81c0b02c8b81c0b32c9381c0b62c9b81c0ba2c9b81c0be2ca381c0c32ca381c0c72ca381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13941 :=
  Segment.checked (readColumns 128 0x1dae0700b09c4e06d8b09c02c174b81c02d277b81c02d27a381c02e27c381c02f27db81c03027f381c031280381c032281381c034281b81c035282381c037282b81c039282b81c03b282b81c03d282b81c03f282b81c041282b81c043282381c046282381c048282381c04b281b81c04e281b81c051281381c054281381c057281381c05b281381c05f281381c063280b81c067280b81c06c281381c071281381c077281381c07d281b81c083282381c08a282381c090282b81c096283381c09c283381c0a1283b81c0a5284381c0a9284381c0ac284381c0af284381c0b3283b81c0b6282b81c0ba281b81c0bd280b81c0c127f381c0c527cb81c0ca279b81c0cf274b81c0d820000000056a4057288160a0c5907f1671f05a87916c9dc5bc761701d05c8e0701cc9cee0701c89d4e0701c89dae0701c89e0e0701c49e4e0701c49eae0701c89eee0701c89f4e0701cc9f8e0701d09fce0701d49fee0701d8a02e0701e0a06e0701e8a08e0701f0a0ae0701f8a0ce070200a0ee070208a0ee070214a10e070220a0ee07022ca0ee070238a0ce070244a0ae070254a06e070264a00e0702749fae0702889f2e07029c9eae0702b09e2e0702c89dae0702e09d4e0702fc9cce070320a350871381c0d438ebf463af518ebac63ae318eb81c0de28eb81c0db28eb81c0d828e381c0d528db81c0d228db81c0d028d381c0ce28cb81c0cc28bb81c0ca28b381c0c828ab81c0c628a381c0c5289381c0c4288381c0c2287b81c0c1286b81c0c0285b81c0bf284b81c0bf283b81c0be282b81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨16,24,176,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13315 :=
  Segment.checked (readColumns 128 0x83b81c0b9282b81c0b9281381c0b8280381c0b827eb81c0b927d381c0b927bb81c0ba279b81c0bb278381c0bc276b81c0be274b81c0bf272b81c0c22703105b8c810000000000000075b81c0dd27ab81c0da27e381c0d9281b81c0d8284381c0d8286b81c0d8288b81c0d928ab81c0d928cb81c0d928e381c0da28fb81c0db291381c0db292b81c0dc293b81c0dd294b81c0de295b81c0de29638065ae019738065ee15aa98a5ee55f27ca5ceb62268a5af164a58a56f866a48a51016823ca430d692309a68a169a205a68616a2105a882169a005a67f1699f45a47b1691e85a2781681dc59e761671d4598741651cc592721631c4588711609c057a7015c9bc56a6f1581bc5586e175381c0dc521bcdece070355387137fb81c0d24a1cce0ce07033d1877386b81c0cc289b81c0c928cb81c0c728f381c0c4292381c0c2294b81c0bf297381c0bd299b81c0ba29c381c0b829eb81c0b52a1381c0b22a3381c0b02a5b81c0ad2a8381c0aa2aa381c0a72ac381c0a52ae381c0a22b0381c0a02b2381c09d2b4381c09b2b6381c0992b7b81c0982b9381c0982bab81c0972bc381c0982bdb81c0982beb81c0982c0381c0992c1381c09a2c2381c09b2c3381c09d2c4381c09e2c5381c0a02c6381c0a32c6b81c0a62c7b81c0a82c8381c0ab2c8b81c0ae2c9381c0b22c9b81c0b52ca381c0b92ca381c0bd2cab81c0c22cab81c0c72cab81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13759 :=
  Segment.checked (readColumns 128 0x1dae0700ac9c6e06d8ac9c02b175381c02b278381c02c27ab81c02d27cb81c02d27e381c02e27fb81c02f281381c031282381c032283381c033283b81c035284381c037284b81c039284b81c03b284b81c03d284b81c03f284b81c041284b81c044284b81c046284381c049284381c04c283b81c04f283381c052283381c055282b81c058282b81c05c282381c060282381c064281b81c069281b81c06d281b81c073281381c078281381c07e281381c083281b81c089281b81c08f281b81c095281b81c09a281b81c09f282381c0a3282381c0a7282381c0ab281b81c0af281b81c0b3281381c0b6280381c0ba27f381c0be27db81c0c327c381c0c8279381c0ce274b81c0d820000000000582485768a161a14594811681f85ac7c16d9e85c079171b81c077273381c076274381c076275b81c075277381c075278381c075279b81c07527ab81c07627bb81c07627cb81c07827db81c07927eb81c07a27f381c07c27fb81c07e280381c07f280b81c082281381c084281b81c086281b81c089281b81c08c281381c08f281381c093280381c09627fb81c09a27eb81c09e27d381c0a227bb81c0a727a381c0ac278381c0b2276b81c0b8274b81c0bf273381c0c828a431c4e070350e36fe18dbd8636ec18db90636e018e381c0db28db81c0d828db81c0d528db81c0d228db81c0d028d381c0cd28d381c0cb28cb81c0c928c381c0c728bb81c0c528ab81c0c328a381c0c2289b81c0c0288b81c0bf288381c0be287381c0bd286381c0bc285b81c0bb284b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨24,32,160,176,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13573 :=
  Segment.checked (readColumns 128 0x20ae0702eca06e0702eca00e0702ec9fce0702ec9f6e0702ec9eee0702f09e8e0702f49e0e0702fc9d8e0703009d0e07030c9c8e0703149beca10000000000000000076b81c0dc27b381c0d927eb81c0d9281b81c0d8284381c0d8286b81c0d9288b81c0d928ab81c0da28c381c0db28db81c0db28f381c0dc290b81c0dd291b81c0de292b8064ee0194b80654e05baa4a56e360284a58e863a6ca56ee66a5ca56f46924ca52fb6b240a4d036ca34a3f0e6d2289b68716da145b88216e2005b87e16e1f45b87b16d9e45b67716d9d85b47416c9cc5b07216b9c05ac6f16a1b85a46d1689b059c6c1661ac5926a1631a85846915f1a45726815a1a055c68176b81c0da539a4df0e0703553e6a380b81c0d14c1b0e10e070339246e387381c0cb459c4e2ae070325067538d381c0c6290381c0c3292b81c0c0295b81c0be298381c0bb29ab81c0b829d381c0b529fb81c0b22a1b81c0af2a4381c0ac2a6b81c0a92a8b81c0a62aab81c0a32ad381c0a02af381c09e2b0b81c09b2b2b81c0992b4b81c0972b6381c0952b8381c0942b9b81c0942bb381c0952bc381c0952bdb81c0962bf381c0962c0381c0972c1381c0992c2b81c09a2c3b81c09c2c4381c09f2c5381c0a12c6381c0a42c6b81c0a62c7381c0a92c8381c0ac2c8b81c0af2c9381c0b32c9381c0b62c9b81c0ba2ca381c0be2ca381c0c32ca381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13935 :=
  Segment.checked (readColumns 128 0x1e6e0700ac9d6e0702cd6686430ad1b42c171381c02c275381c02c278381c02d27a381c02e27c381c02f27db81c03027f381c031280381c032281381c033281b81c035282381c037282b81c038283381c03a283381c03c283381c03e283381c041282b81c043282b81c045282381c048282381c04b281b81c04e281b81c051281b81c054281381c057281381c05a281381c05e280b81c062280b81c067280b81c06b280b81c070280b81c076281381c07c281381c082281b81c088281b81c08e282381c094282b81c09a282b81c09f283381c0a3283381c0a7283381c0ab283381c0af283381c0b2282b81c0b5282381c0b9281381c0bd280381c0c127e381c0c527c381c0ca279381c0d0272b81c0dc20000000005924057889162210596801689f45ac7b16d9e45c078171b81c076273381c075274b81c075276381c074277381c074278b81c07427a381c07427b381c07427cb81c07527db81c07627eb81c07727f381c078280381c07a281381c07c281b81c07d282381c07f282b81c082283381c084283381c087283b81c089283b81c08c283381c090282b81c093282381c097281381c09b27fb81c09f27e381c0a327cb81c0a827ab81c0ad278b81c0b3276b81c0ba274b81c0c1272b81c0ca28dc11c0d728ebe863af218eb9c63ae018eb81c0dd28eb81c0d928e381c0d628e381c0d328db81c0d128db81c0ce28d381c0cc28cb81c0ca28c381c0c828b381c0c628ab81c0c528a381c0c3289381c0c2288b81c0c0287b81c0bf286b81c0be285b81c0bd284b81c0bc283b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨24,32,176,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13340 :=
  Segment.checked (readColumns 128 0x212e0702e0a0ee0702dca0ae0702dca04e0702d8a00e0702d89fae0702dc9f4e0702dc9eee0702e09e8e0702e49e0e0702e89dae0702ec9d4e0702f49cce0702f89c4e0703049bcc416bb2440000000000001dce0703709eee0703689fce070364a08e070360a14e070360a1ee070360a26e070360a2ee070360a36e070364a3ce070364a42e070368a48e07036ca4ee07036ca52e070370a56e070374a5ae070378a5ee070378a60e0198b80664e01993856ea12993997c9b298bad88962983c992922973e5988f295c099e8c291c39a28a268a1c5a4851692105a4821692005a47e1689f45a27b1681e859e781679dc59c761661d4596741649cc58e721629c45847115f9c05786f15c1bc5686f1579b85546e176b81c0da511bcdf0e0703513471380381c0d1499cce0ee0703391677386b81c0cb289b81c0c928cb81c0c628f381c0c4292381c0c1294b81c0bf297381c0bc299b81c0ba29c381c0b729eb81c0b52a1381c0b22a3381c0af2a5b81c0ac2a8381c0aa2aa381c0a72ac381c0a42ae381c0a22b0381c09f2b2381c09d2b4381c09b2b6381c0992b7b81c0982b9381c0972bab81c0972bc381c0972bdb81c0982beb81c0982c0381c0992c1381c09a2c2381c09b2c3381c09d2c4381c09e2c5381c0a02c6381c0a22c7381c0a52c7b81c0a82c8381c0ab2c8b81c0ae2c9381c0b22c9b81c0b52ca381c0b92cab81c0bd2cab81c0c22cab81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13739 :=
  Segment.checked (readColumns 128 0x1e6e0700a89d8e0702cd6685428a91b42a171381c02b275381c02b278381c02c27ab81c02c27cb81c02d27eb81c02e280381c02f281381c030282381c032283381c033283b81c035284381c036284b81c038285381c03a285381c03c285381c03e285381c041284b81c043284b81c046284b81c048284381c04b283b81c04e283b81c051283381c054283381c058282b81c05b282381c05f282381c064281b81c068281b81c06d281381c072281381c077281381c07d281381c082281381c088281381c08e281381c093281381c099281381c09d281b81c0a2281b81c0a6281b81c0aa281381c0ae281381c0b2280b81c0b627fb81c0ba27eb81c0be27d381c0c327b381c0c8278b81c0cf272b81c0db2000000000005a24857c8b16321859a83169a005b07e16e9f05c07b172381c079273b81c079275381c078276381c078277b81c078278b81c07827a381c07827b381c07927c381c07a27d381c07b27db81c07c27eb81c07e27f381c08027fb81c081280381c083280b81c086281381c088281381c08b281381c08e281381c091280b81c094280381c09827f381c09c27e381c0a027cb81c0a427b381c0a9279b81c0ae277b81c0b4276381c0ba274381c0c1272b81c0ca28bc1dc0d728dbec636f318dba4636e118db81c0dd28db81c0da28db81c0d728db81c0d428db81c0d128d381c0ce28d381c0cc28cb81c0c928cb81c0c728c381c0c528bb81c0c328ab81c0c228a381c0c0289b81c0bf288b81c0bd288381c0bc287381c0bb286381c0ba285b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨16,32,128,192,81920,98304⟩ := (cutB 160 (cutF 90112 (cutA 24 b0_ok b1_ok) (cutA 24 b2_ok b3_ok)) (cutF 90112 (cutA 24 (cutB 176 b4_ok b5_ok) (cutB 176 b6_ok b7_ok)) (cutA 24 (cutB 176 b8_ok b9_ok) (cutB 176 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
