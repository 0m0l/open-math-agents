import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
def b0 : Box := ⟨56,64,256,276,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14024 :=
  Segment.checked (readColumns 128 0x89381c0b3288b81c0b1288b81c0ae288381c0ac288381c0aa287b81c0a8287381c0a6286b81c0a4285b81c0a3285381c0a1284b81c0a0283b81c09f282b81c09d282381c09c281381c09b280381c09a27f381c09927e381c09827cb81c09827bb81c09827a381c097278b81c097277381c097275b81c097274381c097272b81c097271381c09826f2605b298168a6459299160a685dae0703756e9e37cb81c0da281381c0d6284b81c0d3288381c0d128ab81c0ce28db81c0cc28fb81c0c9292381c0c8294381c0c6296381c0c4298381c0c3299b81c0c229bb81c0c229d381c0c229eb81c0c22a0381c0c22a1381c0c22a2b81c0c32a3b81c0c42a4b81c0c52a5b81c0c62a6b81c0c72a7381c0c82a7b81c0ca2a8b81c0cb2a8b81c0cd2a9381c0cf2a9381c0d12a9381c0d32a9381c0d52a9381c0d72a9381c0da2a8b81c0dc2a8381c0de2a7b8469ce51a63a8694ef1a3bd4688fa1a0c046790819b44464d24100000074b81c0d8279381c0d027c381c0cc27eb81c0c9280b81c0c7282b81c0c5284b81c0c4286381c0c3288381c0c228a381c0c128c381c0c028eb81c0bf290b81c0be293381c0bd295381c0bc297b81c0bb29ab81c0ba29d381c0b929fb81c0b82a2b81c0b62a5381c0b52a7381c0b32a9b81c0b22ac381c0b02ae381c0ae2b0381c0ac2b1b81c0ab2b3381c0aa2b4b81c0a92b6381c0a82b7b81c0a72b9381c0a72bab81c0a62bbb81c0a62bcb81c0a62be381c0a72bf381c0a82c0381c0a92c1381c0aa2c2381c0ab2c3381c0ad2c3b81c0af2c4b81c0b22c5381c0b52c5b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12772 :=
  Segment.checked (readColumns 128 0x82381c033280381c03227db81c089448c8deae0702251231377381c0ca652d16888440c15c6e06b0c09bc2f174381c02f277381c02f27a381c02f27cb81c02f27f381c030281381c030283381c031285381c032287381c032288b81c03328ab81c03428bb81c03628d381c03728e381c03928f381c03b290381c03c290b81c03e291381c040292381c043292b81c045292b81c047293381c04a293381c04d293381c04f293381c052292381c055291381c059290381c05c28eb81c06028d381c06428bb81c06828ab81c06c289381c070287b81c074286381c079285381c07d283b81c082282b81c087281381c08b280381c09127f381c09627e381c09b27d381c0a027c381c0a627b381c0ac27a381c0b2279381c0b8277b81c0c02994add6e070320e711f72b81c0d539d4586731319bc4466d0e19a4306670b198c2865f09196c246570919442464b0a19142c63d0d18bc4c400000000000188ab1672945aaa216da845bea017027c5c4e07027c9c8e07027c9cae0702809cce0702849cee0702889cee07028c9d0e0702949d2e0702a09d2e0702a89d2e0702b49d2e0702c09d2e0702cc9d0e0702dc9d0e0702ec9cee0703009cae0703189c8e0703309c4e07035880202f2182b9c610e1184b81c0de285b81c0db286381c0d8286b81c0d5287381c0d1287b81c0ce288381c0cb288b81c0c8288b81c0c6289381c0c3289381c0c0289381c0bd289381c0bb289381c0b8289381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨56,64,256,276,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13897 :=
  Segment.checked (readColumns 128 0x21ce0702d8a1ce0702d0a1ae0702c4a1ae0702bca18e0702b4a16e0702aca14e0702a4a12e0702a0a10e070298a0ee070290a0ae07028ca08e070288a04e070284a00e07027c9fee0702789fae0702749f6e0702749f2e0702709ece07026c9e8e07026c9e2e07026c9dce07026c9d6e07026c9d2e07026c9cce07026c9c6e07026c9c09b16da705aa9c16727458c9e15f27c5dce07037562a537d381c0d9281b81c0d6285381c0d4288381c0d128b381c0cf28db81c0cc290381c0ca292b81c0c9294b81c0c7296b81c0c6298b81c0c529ab81c0c429c381c0c429db81c0c329f381c0c32a0b81c0c32a2381c0c42a3381c0c42a4381c0c52a5381c0c62a6381c0c72a7381c0c82a8381c0c92a8b81c0cb2a9381c0cc2a9b81c0ce2aa381c0d02aa381c0d22aa381c0d42aa381c0d62aa381c0d82a9b81c0da2a9b81c0dd2a93806a2e21a7b9c69cec1a5bc4692f61a33f06850219f42866f131000000074b81c0d8279b81c0d027cb81c0cb27f381c0c8281381c0c6283381c0c4285381c0c3287381c0c1289381c0c028b381c0bf28d381c0be28f381c0bd291b81c0bc293b81c0bc296381c0bb298b81c0ba29b381c0b929e381c0b82a0b81c0b72a3381c0b52a5b81c0b42a8381c0b32aab81c0b12acb81c0b02af381c0ae2b1381c0ad2b2b81c0ac2b4381c0ab2b5b81c0aa2b7381c0a92b8b81c0a82ba381c0a82bbb81c0a72bcb81c0a72be381c0a72bf381c0a82c0381c0a82c1381c0a92c2381c0aa2c3381c0ac2c4381c0ae2c5381c0b02c5b81c0b22c6b81c0b52c7381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12575 :=
  Segment.checked (readColumns 128 0x208e0700c4a00e0700c09f6e070221102f37ab81c087438b8ddce07032994b45a21d0e2e571b81ac2d26f0b45cee0700b49dce0700b49e8e0700b49f2e0700b49fae0700b4a04e0700b8a0ce0700b8a12e0700bca1ae0700c0a22e0700c4a28e0700c8a2ce0700d0a32e0700d4a36e0700dca3ae0700e0a3ce0700e8a40e0700f0a42e0700f8a44e070100a46e07010ca46e070114a48e070120a48e070128a46e070134a46e070140a42e07014ca3ee07015ca3ae070168a36e070178a30e070188a2ce070198a26e0701a8a20e0701b8a1ce0701c8a18e0701dca12e0701f0a0ee070200a0ae070214a06e070228a02e07023c9fee0702509fae0702689f6e07027c9f2e0702949eee0702ac9eae0702c49e6e0702dc9e0e0702fc9d8e070320a672672b81c0d539bc7066d1819ac586671419944866110197c3c65b0e1954386510e192c3c6451018f44840000000000000188a91672905a8a116d27c5be9e1702785c4e0702789c6e0702789c8e07027c9cae0702809cce0702849cee0702889d0e0702909d0e07029c9d2e0702a49d2e0702b09d2e0702bc9d2e0702c89d0e0702d89cee0702ec9cee0702fc9cae0703149c8e0703309c4e0703548001fced18139460ae0183381c0dd284381c0da284b81c0d7285381c0d4285b81c0d1286381c0ce286b81c0cb286b81c0c8287381c0c6287381c0c3287381c0c0287381c0bd287381c0bb287381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨56,64,276,296,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14285 :=
  Segment.checked (readColumns 128 0x218e0702dca18e0702d4a18e0702cca18e0702c0a16e0702b8a16e0702b0a14e0702a8a12e0702a0a10e070298a0ee070290a0ce070288a0ae070284a06e070280a04e070278a00e0702749fce0702709f8e07026c9f4e0702689f0e0702649ece0702609e8e07025c9e4e0702589dee0702589d8e0702589d2e0702549cce0702549c6e0702549be9516d2545a69616525858696177381c0dd5ca60df4e070365609c381b81c0d6285381c0d3288381c0cf28b381c0cc28e381c0c9290b81c0c6292b81c0c4295381c0c1297381c0bf298b81c0be29ab81c0bd29cb81c0bc29e381c0bb29fb81c0bb2a1381c0bb2a2381c0bb2a3b81c0bc2a4b81c0bd2a6381c0be2a7381c0bf2a8381c0c02a8b81c0c12a9b81c0c32aa381c0c52aab81c0c72ab381c0c92abb81c0cb2abb81c0cd2abb81c0cf2abb81c0d22abb81c0d42abb81c0d62ab381c0d92ab381c0db2aab81c0de2a9b806a4e51a83a469cee1a63cc692f91a33fc6850619f43466f171000073b81c0d7278381c0ce27ab81c0ca27d381c0c627f381c0c4280b81c0c2282b81c0c0284381c0bf286381c0be287b81c0be289381c0bd28b381c0bd28d381c0bc28f381c0bc291381c0bc293b81c0bb296381c0bb299381c0ba29c381c0ba29f381c0b92a2381c0b82a4b81c0b82a7b81c0b72a9b81c0b52ac381c0b42ae381c0b32b0381c0b22b1b81c0b12b3381c0b02b4b81c0af2b6381c0ae2b7b81c0ae2b9381c0ad2ba381c0ad2bbb81c0ad2bcb81c0ad2bdb81c0ad2beb81c0ad2c0381c0ae2c0b81c0af2c1b81c0b12c2b81c0b22c3b81c0b42c4381c0b72c4b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13358 :=
  Segment.checked (readColumns 128 0x206e0700d49fee0700d09f4e070229143337ab81c089448c8ddce07032d96b55aa251232571b81ac3126f0c45cee0700c09dce0700c09e6e0700c09f0e0700c09fae0700c4a02e0700c4a0ae0700c8a12e0700c8a18e0700cca20e0700d0a26e0700d4a2ce0700d8a32e0700dca38e0700e4a3ee0700e8a44e0700f0a48e0700f8a4ae070100a4ee070108a50e070110a52e07011ca54e070124a56e070130a56e070138a58e070144a56e070150a52e070160a4ee07016ca4ae070178a44e070188a3ce070198a36e0701a8a30e0701b8a28e0701c8a22e0701dca1ce0701eca16e070200a10e070214a0ae070224a04e070238a00e0702509fae0702649f6e0702789f2e0702909ece0702a89e8e0702c0a812b78b81c0b73a1491dce0702fce891d75b81c0c83a2c55c8e070354e8d0e1a2c28689061a1c0c685001a0bf4680fb19f3e467af819e3dc674f619c3d466ef519abd0666f4198bd065ef4196bd4656f5194bd864cf61923dc642f918fbe8638fb18c3f46270110000662b85a8aa16d2a05bea717029c5c0a7171381c0a7271b81c0a8271b81c0aa272381c0ac272381c0ae272b81c0b0272b81c0b3273381c0b6273381c0b9272b81c0bd272b81c0c2272381c0c7271b81c0cd271381c0d62000007cb9c5fae1180381c0de281381c0db282381c0d8282b81c0d5283b81c0d2284381c0ce284b81c0cb285381c0c8285381c0c5285b81c0c2286381c0c0286381c0bd286381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨56,64,276,296,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14151 :=
  Segment.checked (readColumns 128 0x84381c0bb284381c0b8284381c0b6284381c0b4283b81c0b1283b81c0af283381c0ad283381c0ab282b81c0a9282381c0a7281381c0a6280b81c0a4280381c0a327f381c0a227eb81c0a027db81c09f27cb81c09e27bb81c09d27ab81c09c279b81c09b278b81c09b277b81c09a276381c099275381c099273b81c099272381c0992702645ba9916ba645a099163a685809a177381c0dd5b274df4e070364a06e070358a16e07034ca22e070340a2ee070334a38e070328a42e070320a4ce070314a56e07030ca5ee070304a66e070300a6ce0702fca74e0702f8a7ae0702f4a80e0702f4a86e0702f4a8ce0702f4a90e0702f8a96e0702f8a9ae0702fca9ee070300aa2e070304aa6e07030caa8e070310aace070318aaee070320aaee070328ab0e070330ab0e070338ab2e070340ab2e07034cab2e070354ab0e07035cab0e070368aaee070370aace01aab886a8e71a93ac6a0f01a73d4696fb1a44046890819fc3c671191000074381c0d7278b81c0ce27b381c0c927db81c0c527fb81c0c2281b81c0c0283381c0bf285381c0be286b81c0bd288b81c0bc28a381c0bb28c381c0bb28e381c0ba290381c0ba292381c0ba294b81c0b9297381c0b929a381c0b929d381c0b82a0381c0b82a3381c0b72a5b81c0b62a8b81c0b62aab81c0b52ad381c0b42af381c0b32b1381c0b22b2b81c0b12b4381c0b02b5b81c0b02b7381c0af2b8b81c0ae2ba381c0ae2bb381c0ae2bcb81c0ad2bdb81c0ad2bf381c0ae2c0381c0ae2c1381c0af2c2381c0b02c3381c0b12c3b81c0b32c4b81c0b52c5381c0b72c6381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13178 :=
  Segment.checked (readColumns 128 0x81b81c03327fb81c03227d381c089448c4deae0702d16888440c11dce07032994b45a221102f571b81ac2f26f0b85cee0700b89dae0700b89e6e0700b89f0e0700b89f8e0700b8a00e0700bca08e0700bca10e0700c0a18e0700c4a1ee0700c8a24e0700cca2ae0700d0a30e0700d4a36e0700dca3ce0700e0a42e0700e8a44e0700f0a48e0700f8a4ae070100a4ce070108a4ee070110a50e07011ca50e070128a52e070130a52e07013ca4ee070148a4ce070158a48e070164a42e070174a3ce070180a36e070190a32e0701a0a2ce0701b0a26e0701c4a20e0701d4a1ae0701e8a14e0701f8a10e07020ca0ae070220a06e070234a00e0702489fce0702609f8e0702749f2e07028c9eee0702a49eae0702bca733479381c0b639fca5dee0702f8e852175b81c0c73a1c65cae070354e89111a24346870a1a1418683031a040467eff19f3f4678fc19dbe8674f919c3e466cf819abe0666f7198bdc65ef7196bdc656f8194be064ef9192be4644fa18fbec63afd18d3f862b0110005f2d0598ab16a2a05b4a616fa945c0a51702945c4e0702989c4e07029c9c6e0702a49c8e0702ac9c8e0702b49cae0702bc9cae0702c89cae0702d49cae0702e49cae0702f49cae0703049c8e0703189c8e0703349c4e0703588000001e8e917cb8c5f8e017f381c0dc280381c0d8281381c0d5281b81c0d2282381c0cf282b81c0cc283381c0c9283b81c0c6283b81c0c3284381c0c0284381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨56,64,256,276,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13767 :=
  Segment.checked (readColumns 128 0x214e0702e4a12e0702dca12e0702d4a12e0702cca10e0702c0a0ee0702b8a0ee0702b0a0ae0702aca08e0702a4a06e0702a0a04e070298a00e0702949fee0702909fae07028c9f6e0702889f2e0702849eee0702809eae07027c9e6e07027c9e0e07027c9dce0702789d6e0702789d2e0702789cce07027c9c6e07027c9c09f16e2805b0a0169284594a2160a8c572a5177381c0dd27d381c0d9281b81c0d6285b81c0d4288b81c0d128bb81c0cf28e381c0cd290b81c0cb293381c0ca295381c0c8297381c0c7299381c0c629b381c0c529cb81c0c529e381c0c529fb81c0c52a1381c0c52a2b81c0c52a3b81c0c62a5381c0c62a6381c0c72a7381c0c82a8381c0c92a8b81c0ca2a9b81c0cc2aa381c0cd2aab81c0cf2aab81c0d12ab381c0d32ab381c0d52ab381c0d72ab381c0d92aab81c0db2aa381c0dd2aa3806a4e41a8ba069eed1a6bc8696f81a43f46890419fc2c673141000000074b81c0d8279b81c0cf27d381c0ca27fb81c0c7281b81c0c5283b81c0c3285b81c0c1287b81c0c0289b81c0bf28bb81c0bd28db81c0bc28fb81c0bb292381c0ba294b81c0ba296b81c0b9299381c0b829c381c0b729eb81c0b62a1b81c0b52a4381c0b42a6b81c0b32a9381c0b22abb81c0b12adb81c0b02b0381c0ae2b2381c0ad2b3b81c0ac2b5381c0ab2b7381c0aa2b8b81c0aa2b9b81c0a92bb381c0a92bcb81c0a82be381c0a82bf381c0a82c0381c0a92c1b81c0a92c2b81c0aa2c3b81c0ab2c4b81c0ac2c5381c0ae2c6381c0b02c6b81c0b22c7b81c0b52c8381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12342 :=
  Segment.checked (readColumns 128 0x208e0700bca00e0700b89f6e07021d0e2d37ab81c0b359a190c2c477381c0ca652cd6686430ad5c6e06b0ac9bc2a173b81c02a277381c02a279b81c02a27c381c02a27eb81c02b280b81c02b282b81c02c284b81c02d286b81c02e288381c02f289b81c03028b381c03128c381c03328d381c03428e381c03628eb81c03828f381c03a290381c03c290381c03e290b81c041290b81c043290b81c046290b81c048290b81c04b290381c04e28fb81c05128eb81c05528db81c05828cb81c05c28b381c06028a381c064289381c068288381c06c286b81c071285b81c075284b81c07a283b81c07f282b81c084281b81c089280b81c08e27fb81c09327f381c09827e381c09e27d381c0a427c381c0a927b381c0b027a381c0b7278b81c0be276b81c0c7272b81c0d529948c6631f19847465f1a19746465917195c58653151934546471618fc604000000000000000188a7166a885a89f16ca785bc9d1702705c4e0702709c6e0702749c8e0702749cae0702789cce0702809cee0702849cee07028c9d0e0702989d0e0702a09d0e0702ac9d0e0702b89d0e0702c89d0e0702d89cee0702e89cce0702fc9cae0703149c8e0703309c4e07035480001f4eb17fb90602e0181b81c0dd282381c0da283381c0d7283b81c0d4283b81c0d1284381c0ce284b81c0cc284b81c0c9285381c0c6285381c0c3285381c0c1285381c0be285381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨56,60,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14196 :=
  Segment.checked (readColumns 128 0x83b81c0bb283b81c0b9283381c0b7283381c0b5282b81c0b3282381c0b1281b81c0af281381c0ad280b81c0ac280381c0aa27fb81c0a927eb81c0a827e381c0a627d381c0a527cb81c0a427bb81c0a327ab81c0a2279b81c0a1278b81c0a1277b81c0a1276381c0a0275381c0a0273b81c0a0272b81c0a0271381c0a02702805b8a016ca845a8a116728858ea215fa905e8e0703649fee070358a0ee07034ca1ce070340a28e070338a34e070330a40e070328a48e070320a52e07031ca5ae070318a62e070314a6ae070310a72e07030ca78e07030ca7ee07030ca84e07030ca8ae07030ca8ee070310a94e070314a98e070314a9ce070318aa0e07031caa4e070324aa6e070328aaae07032caace070334aace07033caaee070344aaee07034cab0e070354ab0e07035caaee070364aaee07036caace070378aaae11aa3946a6e91a8bb869ef31a6be0694fe1a34106850b19dc5066122100000078381c0d127c381c0ca27f381c0c6281b81c0c3283b81c0c0286381c0bf288381c0bd28a381c0bc28c381c0bb28e381c0ba290381c0b9292b81c0b8295381c0b7297381c0b629a381c0b529cb81c0b429f381c0b32a1b81c0b32a4b81c0b22a7381c0b12a9b81c0b02abb81c0ae2ae381c0ad2b0381c0ac2b2381c0ab2b4381c0aa2b5b81c0a92b7b81c0a82b9381c0a72bab81c0a72bc381c0a62bd381c0a62beb81c0a52bfb81c0a52c1381c0a52c2381c0a62c3381c0a62c4381c0a72c5381c0a92c6381c0aa2c7381c0ac2c7b81c0ae2c8b81c0b02c9381c0b32c9b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12920 :=
  Segment.checked (readColumns 128 0x20ce0700aca02e0700ac9f8e0702150a2a37b381c085428a4ddee07032592b2592110828571b81b028271b81c028275b81c028278b81c02727bb81c02827e381c028280381c028282381c029284381c029286381c02a288381c02b289b81c02c28b381c02d28c381c02f28db81c03028eb81c03228f381c034290381c036290b81c038291381c03a291b81c03c291b81c03e291b81c041291b81c043291b81c046291381c049291381c04c290381c04f28f381c05328e381c05628d381c05a28c381c05e28b381c06228a381c066289381c06a288381c06f287381c073286381c078285381c07d284381c082283381c087282381c08c281b81c091280b81c09727fb81c09c27eb81c0a227db81c0a827cb81c0ae27bb81c0b527a381c0bd278381c0c62984a5d0e070350e6b1f19a4706671919945c6631619845065d13196c4c65712194c4864d13191c5064115100000000000006228c5989f169a705b09a16ea645c099171381c099271b81c099272b81c099273381c09a273b81c09c273b81c09d274381c09f274b81c0a1274b81c0a3275381c0a6275381c0a9275381c0ac275381c0b0275381c0b4274b81c0b8274381c0be273b81c0c3273381c0cb271b81c0d42007c3d05fcea180b94604e1181b81c0de282b81c0dc282b81c0d9283381c0d7283b81c0d4283b81c0d1284381c0cf284381c0cc284381c0c9284381c0c7284381c0c4284381c0c2284381c0c0284381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨60,64,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14239 :=
  Segment.checked (readColumns 128 0x20ee0702f0a0ce0702e8a0ce0702dca0ae0702d4a0ae0702cca08e0702c4a06e0702c0a04e0702b8a02e0702b0a00e0702ac9fee0702a49fae0702a09f8e07029c9f4e0702949f2e0702909eee07028c9eae0702889e8e0702849e4e0702849dee0702809dae0702809d6e0702809d0e07027c9cce07027c9c6e07027c9c09f16ea805b4a016b2805a2a1165284584a2177b81c0db5b298df6e07035ca08e070350a18e070344a24e07033ca30e070330a3ce070328a46e070324a50e07031ca58e070318a60e070314a68e070310a70e07030ca76e07030ca7ce070308a82e07030ca88e07030ca8ee07030ca94e070310a98e070310a9ce070314aa0e070318aa4e07031caa8e070324aaae070328aace070330aaee070334ab0e07033cab0e070344ab2e07034cab2e070354ab2e07035cab2e070368ab0e070370aaee070378aace21aab986a8ea1a93bc6a0f41a6be4694ff1a3c146850d19e45465f2510000075381c0d627ab81c0cd27db81c0c7280b81c0c4282b81c0c1284b81c0bf286b81c0bd288b81c0bc28ab81c0bb28d381c0ba28f381c0b9291381c0b8293b81c0b7295b81c0b6298381c0b529ab81c0b529db81c0b42a0381c0b32a3381c0b22a5b81c0b12a8381c0b02aab81c0af2acb81c0ae2af381c0ad2b1381c0ab2b3381c0aa2b4b81c0a92b6b81c0a82b8381c0a82b9b81c0a72bb381c0a62bcb81c0a62bdb81c0a62bf381c0a52c0381c0a52c1b81c0a62c2b81c0a62c3b81c0a72c4b81c0a82c5b81c0a92c6b81c0ab2c7381c0ad2c8381c0af2c8b81c0b22c9b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12924 :=
  Segment.checked (readColumns 128 0x83b81c02c281b81c02b27f381c085428a8df2e0702150a2a379381c0b359a150a29474b81c0db6db55aac964ac96484420a1dbe28174381c028277b81c02827a381c02827cb81c02827f381c028281381c029283381c029285381c02a287381c02b288b81c02c28a381c02d28bb81c02e28d381c03028e381c03128eb81c03328fb81c035290381c037290b81c039291381c03b291b81c03d291b81c040291b81c042291b81c045291b81c048291381c04b290b81c04e28fb81c05128eb81c05528db81c05828cb81c05c28bb81c06028ab81c064289b81c068288b81c06d287b81c071286b81c076285b81c07a284b81c07f283b81c084282b81c089281b81c08f281381c094280381c09a27f381c09f27e381c0a527d381c0ab27c381c0b227ab81c0ba279381c0c2276381c0cd29ac8066b1c19a464667171994546631419844865d121964446551119444464d11191c4864113100000000000006229459aa0169a745b29c16f26c5c09a171381c09a271b81c09b272b81c09b273381c09c273b81c09d273b81c09f274381c0a1274b81c0a3274b81c0a6274b81c0a8275381c0ac275381c0af274b81c0b3274b81c0b7274381c0bc273b81c0c1273381c0c8272381c0d020007dbb45fee7180b8c604e0181b81c0dd282381c0da282b81c0d8283381c0d5283381c0d2283b81c0d0283b81c0cd283b81c0ca283b81c0c8283b81c0c5283b81c0c3283b81c0c0283b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨56,64,276,296,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 14014 :=
  Segment.checked (readColumns 128 0x206e0702fca06e0702f0a06e0702e8a06e0702dca06e0702d4a06e0702cca04e0702c0a04e0702bca02e0702b4a00e0702ac9fee0702a49fae0702a09f8e07029c9f6e0702949f2e0702909f0e07028c9ece0702889e8e0702849e4e0702809e0e07027c9dce0702789d8e0702749d4e0702749cee0702749c8e0702749c09d16f2745b29d16a2745989e16227857a9f177381c0dd58294df6e070364a08e070358a16e07034ca24e070340a30e070334a3ae07032ca44e070324a4ee070318a58e070314a60e07030ca68e070304a6ee070300a76e070300a7ce0702fca82e0702fca88e0702fca8ee0702fca94e0702fca98e070300a9ee070304aa2e070308aa4e07030caa8e070310aace070314aaee07031cab0e070324ab2e07032cab4e070334ab4e07033cab4e070344ab4e070350ab4e070358ab4e070360ab2e07036cab2e070374ab0e01abb906aae81a9bb46a2f21a7bdc698fd1a4c0c68b0a1a04446731b1000074381c0d6278b81c0cd27bb81c0c827e381c0c4280381c0c1282381c0bf284381c0bd285b81c0bc287b81c0bb289381c0ba28b381c0b928d381c0b928eb81c0b8290b81c0b8293381c0b8295381c0b7298381c0b729b381c0b729e381c0b72a1381c0b62a4381c0b62a6b81c0b52a9b81c0b42abb81c0b42ae381c0b32b0381c0b22b2381c0b22b3b81c0b12b5381c0b02b7381c0b02b8b81c0af2b9b81c0af2bb381c0ae2bcb81c0ae2bdb81c0ae2bf381c0ae2c0381c0ae2c1381c0af2c2381c0af2c3381c0b02c4381c0b12c5381c0b32c5b81c0b52c6b81c0b72c7381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13020 :=
  Segment.checked (readColumns 128 0x81b81c03127fb81c088440bcdf4e07021d0e2e37ab81c0b45a21d0e2e477381c0ca652d16887438b55c6e06b0b09bc2c173b81c02c276b81c02b279b81c02b27bb81c02c27e381c02c280381c02c282381c02d284381c02d285b81c02e287381c02f289381c03028ab81c03128c381c03328d381c03428eb81c036290381c038290b81c039291b81c03b292381c03e292b81c040292b81c042293381c045293381c048293381c04a293381c04d292b81c050291b81c054290b81c05728f381c05b28e381c05e28cb81c06228bb81c06628a381c06b289381c06f287b81c073286381c078285381c07d284381c082282b81c087281b81c08c280b81c09127fb81c09727e381c09c27d381c0a227c381c0a827b381c0ae279b81c0b529d4c1e0e0702f4e7f2576381c0c73a0c75cae070350e87151a14446830d1a0c286810719fc1467d0319ec04678ff19d3f8672fd19bbf066cfb19a3ec666fa198be865efa196be8656fa194be864efb192bec646fc1903f463cfe18dbfc62f0118841840182b0166aa45a8a616d2905bca41702905c0a4171381c0a5271381c0a6271b81c0a7272381c0a9272381c0ac272b81c0ae272b81c0b1272b81c0b4272b81c0b8272b81c0bc272b81c0c1272b81c0c6272381c0cd271381c0d620000000079b985eee017cb81c0dd27db81c0da27eb81c0d627f381c0d3280381c0d0280b81c0cd280b81c0ca281381c0c7281b81c0c4281b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨56,64,276,296,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13863 :=
  Segment.checked (readColumns 128 0x1fce07030c9fce0703009fce0702f89fce0702ec9fce0702e49fce0702dc9fce0702d09fae0702cc9f8e0702c49f8e0702bc9f4e0702b49f2e0702b09f0e0702a89eee0702a49eae0702a09e8e07029c9e4e0702989e0e0702949dee0702909dae07028c9d6e0702889d2e0702849cce0702849c8e0702849c0a116f2845b4a116b2845a0a216428c580a415c2945dce0703749f6e070364a08e070358a18e07034ca26e070340a32e070338a3ce070330a46e070324a50e070320a5ae070318a62e070310a6ae07030ca72e070308a78e070304a80e070304a86e070300a8ce070300a92e070300a96e070304a9ce070304aa0e070308aa4e07030caa8e070310aace070314aaee07031cab2e070320ab4e070328ab4e070330ab6e070338ab8e070340ab8e070348ab8e070350ab8e07035cab6e070364ab6e07036cab4e070378ab2e11ac3946aeea1aabb86a6f31a83e469cfe1a541468d0b1a0c4c6731e1000074381c0d6279381c0cc27c381c0c727eb81c0c3280b81c0c0282b81c0be284b81c0bc286b81c0ba288381c0b928a381c0b828bb81c0b728db81c0b728fb81c0b6291b81c0b6293b81c0b6296381c0b6298b81c0b529bb81c0b529eb81c0b52a2381c0b52a5381c0b42a7b81c0b42aab81c0b32acb81c0b32af381c0b22b1381c0b12b3381c0b12b4b81c0b12b6b81c0b02b8381c0b02b9b81c0b02bb381c0af2bc381c0af2bdb81c0af2bf381c0af2c0381c0af2c1381c0af2c2b81c0af2c3b81c0b02c4b81c0b12c5381c0b22c6381c0b32c7381c0b52c7b81c0b72c8b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12838 :=
  Segment.checked (readColumns 128 0x206e0700b89fee07021d0e2d37d381c086430b0deae0702cd6686430ad1dce07032994b359a150a2a571b81aa2a26e8a45cce0700a49dae0700a49e4e0700a49eee0700a49f8e0700a4a00e0700a8a06e0700a8a0ee0700aca14e0700b0a1ce0700b4a22e0700b8a28e0700bca2ee0700c4a32e0700c8a38e0700d0a3ce0700d4a40e0700dca42e0700e4a44e0700f0a46e0700f8a46e070100a48e07010ca48e070114a48e070120a46e07012ca44e070138a40e070148a3ce070154a38e070164a34e070174a30e070184a2ae070194a26e0701a4a22e0701b4a1ce0701c8a18e0701dca14e0701eca10e070200a0ce070214a08e07022ca02e0702409fee0702549fae07026c9f6e0702849f2e07029c9eee0702b49e8e0702d49e2e0702f4a772c76b81c0c639fc85cae070350e83191a04546811119fc3867d0b19f42467b0719e4146750319cc086710119bc0066aff19a3f8664fd198bf465efd196bf4658fd1953f4650fd1933f4648fd190bf863eff18e3fc63301189c1440184ad166a9c5a8a416d28c5bca21702885c0a3171381c0a3271381c0a5271b81c0a6271b81c0a8272381c0ab272381c0ad272b81c0b0272b81c0b3272b81c0b7272b81c0bb272b81c0c0272b81c0c5272381c0cc271381c0d5200000000007739c5e6e017b381c0dc27c381c0d927cb81c0d527d381c0d227e381c0cf27e381c0cc27eb81c0c927f381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨56,64,296,316,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13612 :=
  Segment.checked (readColumns 128 0x80381c0c2280381c0bf280381c0bc280b81c0ba280b81c0b7280b81c0b5280b81c0b2280381c0b0280381c0ae27fb81c0ac27f381c0ab27eb81c0a927e381c0a727db81c0a627d381c0a527c381c0a327bb81c0a227ab81c0a127a381c0a0279381c09f278381c09e277381c09d275b81c09c274b81c09c273b81c09b272381c09b2702685ba9a16ba6859e9a162a6857c9b176b81c0dd5927cdf2e070368a04e070358a12e07034ca20e070340a2ce070330a38e070324a42e070318a4ce07030ca54e070304a5ce0702f8a64e0702f0a6ce0702eca74e0702e8a7ae0702e4a80e0702e0a86e0702e0a8ce0702e0a92e0702e4a96e0702e4a9ce0702e8aa0e0702ecaa4e0702f0aa8e0702f4aaae0702fcaaee070304ab0e07030cab2e070314ab4e07031cab4e070324ab6e07032cab6e070338ab6e070340ab6e070348ab6e070354ab4e07035cab4e070368ab2e070370ab0e01ab38c6aae81a9bb46a2f21a73e0696fe1a3c186870e19e45c65f2810073381c0d8276b81c0cf278b81c0ca27ab81c0c627c381c0c327db81c0c127f381c0bf280381c0be281b81c0bd283381c0bc284b81c0bb286381c0bb287381c0bb288b81c0bb28a381c0bc28bb81c0bc28d381c0bc28f381c0bc291381c0bc294381c0bc298381c0bc29c381c0bc2a0381c0bc2a4381c0bc2a7381c0bb2aa381c0bb2ac381c0ba2ae381c0ba2b0381c0b92b1b81c0b92b3381c0b82b5381c0b72b6b81c0b72b8381c0b62b9381c0b52bab81c0b52bbb81c0b52bd381c0b52be381c0b52bf381c0b52c0381c0b62c1381c0b72c2381c0b82c2b81c0ba2c3b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13011 :=
  Segment.checked (readColumns 128 0x202e0700e09fae070231183737cb81c08b458d8de8e0702d96c8b458d51dae07032d96b55aa291434571b81ac3326f0cc5cce0700c89dae0700c89e4e0700c89ece0700c89f6e0700c89fee0700c8a04e0700cca0ce0700cca12e0700d0a18e0700d4a1ee0700d8a24e0700dca2ae0700e0a30e0700e8a34e0700eca38e0700f4a3ee0700f8a42e070100a46e070108a4ae070110a4ce07011ca4ee070124a50e070130a50e07013ca50e070144a4ee070150a4ae070160a46e07016ca42e07017ca3ce070188a38e070198a32e0701a8a2ce0701b8a26e0701cca20e0701dca1ae0701f0a14e070200a0ee070214a08e070228a02e07023c9fee0702549f8e0702689f4e0702809eee0702949eae0702ac9e4e0702c89e0e0702e0a832c76b81c0c03a248dd2e070324e8f1a72381c0d63a44486910d1a3c2068f031a33fc68afb1a2be0688f51a1bcc684f11a03bc67eee19f3b467aec19dbac674ea19c3a466ee919aba0666e8198ba065ee8196ba0656e8194ba464ee9192ba8644eb18fbb0638ed18cbb862aef1883cc612fa1065ad85aab216e2c05c0b01702c45c0b21702cc5c4e0702d49c4e0702dc9c6e0702e89c6e0702f49c6e0703049c6e0703149c6e0703289c6e07033c9c4e07035c8000000000001e0e017a381c0db27bb81c0d727cb81c0d327db81c0cf27e381c0cc27f381c0c827fb81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨56,64,316,336,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13545 :=
  Segment.checked (readColumns 128 0x79381c0ce27a381c0ca27ab81c0c727b381c0c327bb81c0c027c381c0bd27cb81c0ba27cb81c0b727cb81c0b527cb81c0b327c381c0b127c381c0af27bb81c0ad27b381c0ab27ab81c0a927a381c0a8279b81c0a6279381c0a5278b81c0a4277b81c0a2276b81c0a1276381c0a0275381c09f274381c09e272b81c09e271b81c09d2702705b89c16ba6c59e9b16326857c9a176b81c0dd5a270df2e070364a04e070358a14e070348a22e07033ca2ee07032ca38e07031ca44e070310a4ce070300a56e0702f4a5ee0702e8a66e0702e0a6ee0702d8a76e0702d0a7ce0702cca84e0702cca8ae0702c8a90e0702cca94e0702cca9ae0702cca9ee0702d0aa4e0702d4aa8e0702d8aace0702e0ab0e0702e4ab2e0702ecab6e0702f4ab8e0702fcabae070308abce070310abce070318abee070324abee07032cabee070338abee070340abee07034cabee070354abce070360abae07036cab8e070374ab6e01ad3946b0ea1ab3bc6a8f41a93ec69f011a5c2468f111a146467325172b81c0d7275b81c0ce277b81c0c8279381c0c427ab81c0c127c381c0be27d381c0bc27e381c0ba27fb81c0b8280b81c0b7282381c0b6283381c0b5284381c0b5285b81c0b5286b81c0b6287b81c0b6288b81c0b728a381c0b828bb81c0b928d381c0ba28f381c0bb292381c0bb297381c0bc29db81c0bd2a2b81c0bd2a6b81c0bd2a9381c0bd2abb81c0be2adb81c0be2af381c0bd2b1381c0bd2b2b81c0bd2b4381c0bc2b5b81c0bc2b7381c0bc2b8b81c0bb2ba381c0bb2bb381c0ba2bc381c0ba2bdb81c0ba2beb81c0bb2bfb81c0bb2c0381c0bc2c1381c0bd2c2381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13414 :=
  Segment.checked (readColumns 128 0x7f381c03b27db81c08d468e8deee0702311838379b81c0b65b2311837476b81c0cb65ad96c8b458d95c6e06b0d89ba35173381c034276381c034278b81c03427ab81c03427cb81c03427eb81c034280381c034282381c035283b81c036285381c036286b81c037288381c038289381c03928ab81c03b28bb81c03c28d381c03e28e381c03f28f381c041290381c043291381c045292381c047292b81c049293b81c04c294381c04e295381c051295381c054294b81c057293b81c05a292b81c05e291b81c062290381c06528eb81c06928d381c06d28bb81c071289b81c076288381c07a286b81c07f285381c084283b81c089282381c08e280b81c09327f381c09827db81c09e27c381c0a427ab81c0aa2a24d1e6e0702c0e912c78381c0b73a5c95dae0702fce9b1e74b81c0c93a7459c8e070358e9f0d1a7c2069d021a73f469cf81a6bd0698f11a63b8696eb1a53a4692e71a439468ce31a2b88688e11a1b80682e01a0381c0de29f381c0de29e381c0de29db81c0dd29cb81c0dd29bb81c0dd29ab81c0dd299b81c0dd298b81c0dd297b81c0de296381c0de294b81c0de293b80648e0190b8063ce018db80630e118ab8c622e5186ba860ef21067af85aebc1703399cbc2702f45c0bf171381c0c1271381c0c4271b81c0c8271b81c0cc271b81c0d1271381c0d8200000000000000000075381c0d9277b81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨56,64,296,316,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 14150 :=
  Segment.checked (readColumns 128 0x7d381c0c727d381c0c427db81c0c127e381c0be27e381c0bb27e381c0b927e381c0b627e381c0b427db81c0b227db81c0b027d381c0ae27cb81c0ac27c381c0ab27bb81c0a927b381c0a727ab81c0a6279b81c0a5279381c0a3278381c0a2277381c0a1276b81c0a0275b81c09f274b81c09e273381c09e272381c09d2702705bc9c16d26c5aa9b166a6c58a9c15f2705dce070375689f37db81c0d9282381c0d5286381c0d2289381c0cf28cb81c0cc28f381c0c9291b81c0c6294381c0c3296b81c0c1298b81c0bf29ab81c0bd29cb81c0bb29e381c0ba2a0381c0b92a1b81c0b92a3381c0b92a4b81c0b92a6381c0b92a7381c0ba2a8b81c0ba2a9b81c0bb2aab81c0bd2abb81c0be2ac381c0bf2ad381c0c12adb81c0c32ae381c0c52aeb81c0c72af381c0ca2af381c0cc2afb81c0ce2afb81c0d12afb81c0d32af381c0d62af381c0d82aeb81c0db2aeb81c0dd2ae3806b4e51acba46aeee1aabcc6a6f81a83f469b031a542868b111a046466d261073b81c0d6278381c0cc27ab81c0c627cb81c0c127eb81c0be280381c0bb282381c0b9283b81c0b7285381c0b6286b81c0b5288381c0b428a381c0b428bb81c0b328d381c0b428eb81c0b4290b81c0b4292b81c0b5295b81c0b5298b81c0b529c381c0b62a0381c0b62a3b81c0b62a6b81c0b62a9381c0b62ac381c0b62ae381c0b62b0381c0b62b2381c0b62b3b81c0b52b5381c0b52b6b81c0b52b8381c0b52b9b81c0b42bb381c0b42bc381c0b42bdb81c0b42beb81c0b42bfb81c0b42c0b81c0b42c2381c0b52c2b81c0b52c3b81c0b72c4b81c0b82c5381c0ba2c6381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13529 :=
  Segment.checked (readColumns 128 0x80b81c03327eb81c089448c8df2e070225123137a381c0b45a2211030476b81c0ca652d16888440bd5c6e06b0b89ba2e173381c02d276381c02d279381c02d27b381c02d27db81c02d27fb81c02d281381c02e283381c02f284b81c02f286381c030287b81c031289381c03228ab81c03328c381c03528db81c03628eb81c038290381c03a291381c03c292381c03e293381c040294381c042294b81c044295381c047295381c04a295b81c04d295381c050294381c053293381c056292381c05a290b81c05d28fb81c06128e381c06528cb81c06928b381c06e289b81c072288381c076286b81c07b285381c080284381c085282b81c08a281381c08f280381c09527eb81c09b27db81c0a027c381c0a72a14cdece0702b4e8d2c79b81c0b43a4495e0e0702f0e951e76381c0c63a5c59cae070350e990f1a5c28697061a5408692ff1a4bf0690f91a3bdc68cf51a2bcc688f11a1bc0682ef1a03b867eed19ebb0678eb19d3ac670ea19bba866aea199ba8662e9197ba865aea195ba8652ea1933ac646ec190bb063ced18d3b862ef11893d4618fb62ad099eaf16b2b45b8ac1702b05c0ad1702b85c0b01702c85c4e0702d49c6e0702dc9c6e0702ec9c8e0702f89c8e07030c9c8e0703209c8e0703389c4e070358800000000000001d8e0178381c0da279b81c0d627ab81c0d227bb81c0ce27cb81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨56,64,296,316,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13948 :=
  Segment.checked (readColumns 128 0x1e4e0703389e8e0703289eae07031c9ece0703109ece0703049eee0702f89eee0702ec9eee0702e49ece0702dc9ece0702d09eae0702c89eae0702c49e8e0702bc9e6e0702b49e4e0702b09e2e0702a89dee0702a49dce0702a09d8e0702989d6e0702949d2e0702909cee07028c9cae0702889c6e0702889c0a116f2845b6a016ba805a2a0164a80582a015d2845dee0703749f6e070364a0ae070354a18e070348a26e07033ca32e070334a3ee070328a48e07031ca52e070314a5ce070308a64e070300a6ce0702fca74e0702f4a7ce0702f0a82e0702eca88e0702eca8ee0702e8a94e0702e8a9ae0702ecaa0e0702ecaa4e0702f0aa8e0702f4aace0702f8ab0e0702fcab4e070304ab6e070308abae070310abce070318abce070324abee07032cac0e070334ac0e07033cac0e070348ac0e070350ac0e07035cabee070364abee070370abce01aeb886b8e61ad3ac6b0ef1abbd06a8fa1a93fc69d051a5c3068d131a04706692a1073b81c0d6278381c0cb27b381c0c527d381c0c127f381c0bd281381c0ba282b81c0b8284381c0b6286381c0b4287b81c0b3289381c0b228b381c0b228cb81c0b128e381c0b228fb81c0b2291b81c0b2293b81c0b3296b81c0b3299b81c0b329d381c0b42a1381c0b42a4b81c0b42a7b81c0b52aab81c0b52ad381c0b52af381c0b52b1381c0b52b3381c0b52b4b81c0b52b6381c0b52b7b81c0b52b9381c0b52bab81c0b42bc381c0b42bdb81c0b42beb81c0b42bfb81c0b42c1381c0b42c2381c0b52c3381c0b52c4381c0b62c5381c0b72c5b81c0b82c6b81c0ba2c7381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13417 :=
  Segment.checked (readColumns 128 0x80b81c03027eb81c088440bcdf2e07021d0e2e37a381c0b45a21d0e2d476b81c0ca652cd6686430b15c6e06a8b09ba2b173381c02b276381c02b278b81c02a27b381c02b27d381c02b27f381c02b281381c02c282b81c02c284b81c02d286381c02e287b81c02f289381c03028a381c03128bb81c03328d381c03428e381c03628f381c037290b81c039291b81c03b292b81c03e293b81c040293b81c042294381c045294381c048294381c04b293b81c04e292b81c051291b81c054290b81c05828fb81c05c28e381c05f28d381c06328bb81c06828ab81c06c289381c070287b81c075286b81c07a285381c07f284381c084282b81c089281b81c08e280381c09427f381c09927e381c09f27cb81c0a627bb81c0ac2a14c5e8e0702d0e8d2978b81c0bc3a4485d8e070318e951972b81c0d43a54486950d1a5424693051a4c08690ff1a3bf068cfa1a33e068af61a1bd0684f31a0bc8680f019fbbc67aee19e3b8674ed19cbb066eec19b3b0668eb1993ac660eb1973ac658eb1953b064eec192bb0644ed18fbb4638ee18cbc062af41883e58eb02682b05aeab16eaa85c0aa1702ac5c0ad1702bc5c0b1171381c0b4271b81c0b6271b81c0ba272381c0be272381c0c2272381c0c7272381c0cd271381c0d620000000000000000075381c0dc277381c0d6278381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨56,64,316,336,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13025 :=
  Segment.checked (readColumns 128 0x1c4e07035c9cee07033c9d4e0703289d8e0703189dae07030c9dae0703009dce0702f49dce0702ec9dce0702e49dae0702dc9dae0702d49dae0702cc9d8e0702c49d6e0702bc9d4e0702b89d2e0702b09d0e0702ac9cce0702a89cae0702a49c6e0702a09c4e07029c9c0a616ea985b2a516aa9459ca5162a94578a515a29c5dae0703749f4e070364a06e070358a16e07034ca24e070340a30e070330a3ce070324a46e070318a50e07030ca5ae070304a62e0702f8a6ae0702f0a72e0702e8a7ae0702e4a82e0702e0a88e0702dca8ee0702dca94e0702dca9ae0702dcaa0e0702dcaa4e0702e0aaae0702e0aaee0702e8ab2e0702ecab4e0702f0ab8e0702f8abae070300abee070308ac0e070310ac0e070318ac2e070324ac4e07032cac4e070334ac4e070340ac4e070348ac4e070354ac2e07035cac2e070368ac0e070374abee01af3906b8e91ad3b86b0f31ab3e46a8ff1a841869b0e1a44586851f1073381c0d7276b81c0cd278b81c0c727ab81c0c227c381c0bf27d381c0bc27eb81c0b9280381c0b7281381c0b5282b81c0b4283b81c0b3285381c0b2286381c0b1287381c0b2288b81c0b2289b81c0b228ab81c0b328c381c0b428db81c0b528f381c0b6291381c0b7294381c0b7299b81c0b82a0381c0b92a5381c0b92a8b81c0ba2abb81c0bb2adb81c0bb2afb81c0bb2b1b81c0bc2b3b81c0bc2b5381c0bc2b6b81c0bc2b8381c0bc2b9b81c0bb2bb381c0bb2bcb81c0bb2bdb81c0bb2bf381c0bb2c0381c0bb2c1381c0bb2c2381c0bc2c3381c0bd2c3b81c0be2c4b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13355 :=
  Segment.checked (readColumns 128 0x7f381c08b458d8df6e070229143437bb81c08a450ccde6e0702d56a89448c91dae070359accb65ad56a89448c59c6e06a8c09ba30172b81c02f275b81c02f278381c02f27a381c02f27c381c02f27e381c02f27fb81c030281b81c030283381c031284b81c032285b81c032287381c033288381c035289b81c03628ab81c03728bb81c03928cb81c03b28db81c03d28eb81c03f28f381c041290381c043290b81c045291b81c048292381c04a292b81c04d292b81c050291b81c053290b81c05728fb81c05a28eb81c05e28db81c06228c381c06628b381c06a289b81c06e288b81c073287381c077285b81c07c284b81c081283381c086281b81c08b280b81c09127f381c09627e381c09c27cb81c0a227bb81c0a827a381c0af278b81c0b62a2cb9dce0702f8e932575381c0c83a5c71c8e070354e9b131a6c3869b091a6410698ff1a63ec696f71a5bd0694f11a4bbc690ed1a3bac68ce91a2ba0688e61a1b94684e41a038c67ee219eb84678e019d380670e019bb8066ae0199b80662e0197380658e0194b8064ee0192380642e118f384636e218c38c62ae5188ba4618ef182bdd92bb268ae05b0b81703359ab92702e85c0bd171381c0bf271381c0c3271b81c0c6272381c0cb272381c0d0271381c0d8200000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨56,64,256,336,81920,98304⟩ := (cutB 296 (cutF 90112 (cutB 276 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutB 276 (cutF 94208 b4_ok (cutA 60 b5_ok b6_ok)) (cutF 94208 b7_ok b8_ok))) (cutF 90112 (cutB 316 b9_ok b10_ok) (cutB 316 (cutF 94208 b11_ok b12_ok) b13_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
