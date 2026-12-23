import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
def b0 : Box := ⟨192,200,256,272,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13749 :=
  Segment.checked (readColumns 128 0x71b81c0d9273381c0d5274381c0d2274b81c0cf275b81c0cc276381c0c9276b81c0c6277381c0c3277b81c0c0278381c0be278b81c0bb279381c0b8279381c0b6279b81c0b327a381c0b027a381c0ae27a381c0ab27ab81c0a927ab81c0a727a381c0a527a381c0a327a381c0a1279b81c09f279381c09d279381c09b278b81c09a278381c098277b81c097277381c095276b81c094275b81c092275381c091274381c090273381c08f272381c08e271381c08d2702345bc8c16da305ae8b16922c59a8a16322857e8a15c2285eae070369608b380381c0d654234e12e0703494290388b81c0cf28c381c0cb28f381c0c8292381c0c4295381c0c1297b81c0be29a381c0ba29c381c0b729eb81c0b42a0b81c0b22a2b81c0af2a4b81c0ae2a6381c0ac2a8381c0ab2a9b81c0aa2ab381c0aa2acb81c0aa2ae381c0aa2afb81c0ab2b0b81c0ab2b2381c0ac2b3381c0ad2b4381c0af2b5381c0b12b5b81c0b32b6b81c0b52b7381c0b82b7b81c0ba2b8381c0bc2b8b81c0bf2b9381c0c12b9b81c0c32b9b81c0c62b9b81c0c92ba381c0cb2ba381c0ce2ba381c0d02b9b81c0d32b9b81c0d62b9381c0d92b9381c0db2b8b81c0de2b83886dee71b73b06d8f31b53e46d3001b3421cce07034cec90f75381c0cc3b0c59dae07031cebd1c78381c0c33adc85e6e070300eaf277ab81c0bd3a94b9f0e0702ece95377d381c0b937eb81c0b727fb81c0b6280b81c0b5281b81c0b4282b81c0b3284381c0b2285381c0b1286381c0b1287381c0b0288381c0af289381c0af28a381c0ae28b381c0ae28bb81c0ad28cb81c0ad28d381c0ad28e381c0ad28f381c0ad290381c0ad292381c0ad2a24ae571289381c0ad4a5c562ae0702b0ea3188c381c0ac3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 14299 :=
  Segment.checked (readColumns 128 0x228e0702994c6b38a381c0a45219ce28e0702894464389b81c0a050180e26e07027d3e5d389381c09d4e968e24e0702713857388b81c0be5f26d3655488381c0bd5ea653252487381c0bc5e2613050486381c0bc5e25d2e4d485381c0bb5da592c4b484381c0bb5da552a49482b81c0c35e91ce04e070329784537f381c0cf5e910df4e0703517e4237a381c0d961104dd8e0703758e403670f85ae3d1700f45c8e0700f09d0e0700f09d8e0700ec9e0e0700ec9e6e0700ec9eee0700ec9f4e0700ec9fae0700eca00e0700f0a06e0700f0a0ce0700f4a12e0700f8a18e0700fca1ee070100a22e070104a28e07010ca2ce070110a30e070118a36e07011ca3ae070124a3ee07012ca42e070138a46e070140a4ae070148a4ce070154a4ce070160a4ce07016ca4ee070178a4ee070184a4ae070190a46e0701a0a3ee0701b0a36e0701c0a2ee0701d0a26e0701e0a1ee0701f4a16e070204a10e070218a08e07022ca02e0702409fce0702589f6e0702709f0e0702889eae0702a09e4e0702bca712577b81c0b739dc79d8e070300e7b1674381c0cb39f43467f0619f40467afc19ebdc678f319dbc0674ed19cbac670e919bb9c66ae619a390666e3198b88660e1197380658e0195b80652e0193b8064ae0191b81c0de290b8063ee018eb80634e018c38062ae018938461ee2186390612e5183398604e817fba85f4ec100000000000703545c0d61703645c0de1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨192,200,256,272,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13492 :=
  Segment.checked (readColumns 128 0x1c0db171b81c0d6272b81c0d2273b81c0cf274381c0cc274b81c0c9275381c0c6275b81c0c3276381c0c0276b81c0be277381c0bb277381c0b8277b81c0b6278381c0b3278381c0b1278381c0ae278b81c0ac278b81c0a9278b81c0a7278381c0a5278381c0a3277b81c0a2277b81c0a0277381c09e276b81c09d276381c09b275b81c099275381c098274b81c097274381c095273381c094272b81c093271b81c0922702445be9116ea405b48f16ba3c5a68e1672385928e1612385788d15aa385eae0703655690380b81c0d551250e14e070348a24e07033ca32e07032ca3ee070320a4ae070314a56e070308a60e0702fca6ae0702f0a74e0702e8a7ce0702dca84e0702d4a8ce0702cca94e0702c4a9ce0702bcaa2e0702b8aaae0702b8ab0e0702b4ab6e0702b4abce0702b4ac0e0702b4ac6e0702b8acae0702b8ad0e0702bcad4e0702c4ad8e0702ccadae0702d4adee0702dcae0e0702e4ae2e0702ecae4e0702f4ae6e070300ae8e070308aeae070314aeae07031caece070328aece070330aece07033caece070344aeae070350aeae07035cae8e070368ae8e070370ae6e01b938c6e2e81b83b86dcf41b6be86d7011b4429cce07034cecd1175b81c0cb3b1c5ddce070318ec11d78b81c0c23aec8de8e0702fceb3297b381c0bc3aa4c1f2e0702e8e99387db81c0b837f381c0b6280381c0b5281381c0b4282b81c0b3283b81c0b2284b81c0b1285b81c0b0287381c0af288381c0ae289381c0ad28a381c0ad28b381c0ac28c381c0ac28cb81c0ac28d381c0ab28e381c0ab28f381c0ab290381c0ab291381c0ab292381c0ab2a2cae571289381c0ab4a6c5a2ce0702acea7198cb81c0ab3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 14113 :=
  Segment.checked (readColumns 128 0x22ae0702954a6938ab81c0a351994e28e070285426138a381c09f4f978e26e0702793c5b389b81c09c4e160e24e07026d3655388b81c0bd5ea653252488381c0bc5e2613050487381c0bc5e25d2e4d486b81c0bb5da592c4b485b81c0bb5da552a49484381c0cd66ae974944a11d60ae0703157445381381c0ca5d10cdfce07033d784137d381c0d45f100de8e070361823e376381c0dd630f4d9a3c16b8ec5c03a172381c03a274381c039275b81c039277b81c039279b81c03927b381c03927cb81c03927e381c03927fb81c039281381c03a282b81c03b284381c03c285b81c03d286b81c03e288381c03f289381c04028ab81c04228bb81c04428cb81c04528db81c04728eb81c04928fb81c04c290b81c04e291381c050291b81c053291b81c056291b81c059291b81c05c291381c05f290b81c06328f381c06628db81c06a28bb81c06e28a381c072288381c077286b81c07b285381c080283381c085281b81c08a280381c08f27f381c09527db81c09a27c381c0a127ab81c0a7279b81c0ae278381c0b629b48dd8e0702fce731a74381c0ca39dc446790a19dc146770019d3ec674f719cbd0670f119bbbc66ced19a3ac666ea1993a0662e7197b9865ce5196390654e4194b8c64ee3192b88646e2190b8863ee218eb88636e218cb8c62ce3189b90620e5187398616e7183ba0608ea180bac5faed17bbc440000000001b4d81703545c0d61703645c0de1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨192,200,272,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13292 :=
  Segment.checked (readColumns 128 0x6e3505c0ce171b81c0ca272381c0c6273381c0c2273b81c0bf274381c0bc274b81c0b9275381c0b6275b81c0b3276381c0b1276b81c0ae276b81c0ac276b81c0a9276b81c0a7276b81c0a5276381c0a3276381c0a1276381c09f275b81c09e275381c09c274b81c09a274b81c099274381c097273381c096272b81c094272381c093271381c0922702445bc9016da3c5b08f16aa385a08d165a345888c15f23056e8c17ab81c0da57238e00e0703594c90384b81c0d24ea54e22e07033ca30e070330a3ce070320a48e070314a54e070304a5ee0702f4a68e0702e0a72e0702d4a7ae0702c4a82e0702b8a8ae0702aca92e0702a4a9ae0702a0aa0e070298aa8e070298aaee070294ab4e070294abae070298ac0e070298ac4e07029cacae0702a0acee0702a4ad2e0702acad6e0702b4adae0702bcadce0702c4ae0e0702d0ae2e0702d8ae4e0702e0ae6e0702ecae8e0702f4aeae070300aeae07030caece070314aece070320aece07032caece070338aece070340aece07034caeae070358aeae070364ae8e070370ae6e01b93906e2e91b83c06def71b6bf86d70672b81c0d33b4c35d4e07032cecf1376b81c0c53b2461e0e070304ec31e79381c0bd3af48deae0702e8eb5287c381c0b83ab4b5f4e0702d8ea1347e381c0b43a2d01fce0702c8e00e0702c4a04e0702c0a08e0702bca0ce0702bca10e0702b8a14e0702b4a18e0702b4a1ce0702b0a1ee0702b0a22e0702aca26e0702aca2ae0702aca2ce0702aca2ee0702aca30e0702b0a30e0702b0a32e0702b4a32e0702b8a32e0702b8a34e0702bca8d348db81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 14758 :=
  Segment.checked (readColumns 128 0x222e0702912c73388381c0a34e9b8e1ee0702954a88441a921ee07028d4666387381c0c160a854262487381c0c060281405f486b81c0bf5fa793c5c486381c0bf5fab95c9d4e965616e0702f97cad56a6d3656585381c0bd5eab1589a4d151612e0702e96a51383b81c0bf5a93ce0ae0703116a4d381b81c0c85b92ce00e070335724937eb81c0d15d91cdf0e0703557c45379b81c0d960910dd6e0703758c423669045ac4016f8fc5c6e0700fc9cee0700f89d6e0700f49dce0700f49e2e0700f49eae0700f49f0e0700f49f6e0700f49fce0700f4a02e0700f8a08e0700f8a0ce0700fca12e070100a18e070104a1ce070108a22e070110a26e070114a2ae07011ca2ee070120a34e070128a38e070130a3ce070138a40e070140a42e07014ca44e070154a46e070160a46e07016ca46e070178a46e070184a44e070194a42e0701a0a40e0701b0a3ce0701bca36e0701cca2ce0701e0a24e0701f0a1ce070204a14e070214a0ce070228a04e0702409fee0702549f8e07026c9f2e070284a69327ab81c0a839dca1e4e0702bce7d2177b81c0b63a046dd8e0702fce831374381c0cb3a142c687041a13f8684f91a0bd0682ef1a03b067ee919f39c67ae419e388676e119d380672e070378a6ee070374a6ce070370a6ae07036ca66e070368a64e070364a60e070364a5ce070360a5ae070360a56e07035ca52e07035ca4ee07035ca4ae07035ca46e07035ca40e07035ca3ce070360a36e070360a32e070364a2ce070364a28e070368a22e07036ca1ce07036ca18e070370a12e070374a0ce070374a06e070378a00e017eb805f4e017bb845e8e2178b8c5dae51000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨192,200,272,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13003 :=
  Segment.checked (readColumns 128 0x6c34c5bccc1703205c4e0703109c6e0703009cae0702f49cce0702e89cee0702dc9cee0702d09d0e0702c49d0e0702bc9d0e0702b49d0e0702ac9d0e0702a49d0e07029c9d0e0702949cee07028c9cee0702849cce07027c9cce0702749cae0702709c8e0702689c6e0702649c4e0702609c09716f2585b89516d2505ae9316a2485a29216624458e9116024057490159a445eae0703655293380b81c0d5285381c0d2288b81c0cf28cb81c0cc28fb81c0c9292b81c0c5295b81c0c2298381c0be29ab81c0bb29d381c0b729f381c0b42a1b81c0b22a3b81c0af2a5b81c0ad2a7381c0ab2a9381c0aa2aab81c0a92acb81c0a92ae381c0a82afb81c0a92b0b81c0a92b2381c0a92b3381c0aa2b4b81c0ab2b5b81c0ad2b6b81c0af2b7b81c0b12b8381c0b32b9381c0b52b9b81c0b72ba381c0ba2bab81c0bc2bb381c0bf2bbb81c0c12bbb81c0c42bc381c0c62bc381c0c92bc381c0cc2bc381c0cf2bc381c0d12bc381c0d42bbb81c0d72bbb81c0da2bb381c0dd2bab806e8e51b9bac6e4f11b8be06deff1b6c1dcce070348ed70e75381c0ca3b4451dce070314ecd1a78b81c0c03b1c7de6e0702f4ec1247b381c0ba3ae4a9f2e0702dceaf2f7db81c0b53a94d9fae0702cce00e0702c4a04e0702c0a08e0702bca0ce0702b8a10e0702b4a14e0702b4a18e0702b0a1ae0702aca1ee0702aca22e0702a8a26e0702a8a2ae0702a4a2ce0702a4a30e0702a4a32e0702a4a34e0702a8a34e0702aca34e0702aca34e0702b0a36e0702b4a36e0702b4a91378e381c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 14576 :=
  Segment.checked (readColumns 128 0x224e0702912471388b81c0a44c1b0e20e07028d3e67388381c0c160a894463487b81c0c0602c160a05018161ce07030180b05827d3e5d587381c0bf5fab95c9d4e96961ae0702f97cad56a713857586381c0bd5ead56aac562693454685b81c0b758144e12e0702f1624f383b81c0c059130e0ae070311664a381b81c0c95a920e00e0703356e4637eb81c0d15c914df2e0703557843379b81c0d960104dd8e0703758a403668fc5ac3e16f8f45c6e0700f09cee0700f09d4e0700ec9dae0700ec9e2e0700ec9e8e0700ec9eee0700ec9f4e0700ec9fae0700eca00e0700f0a06e0700f0a0ae0700f4a10e0700f8a14e0700fca1ae070100a1ee070104a22e07010ca28e070110a2ce070118a30e070120a34e070128a36e070130a3ae070138a3ee070144a3ee070150a3ee070158a40e070164a3ee070170a3ee070180a3ce07018ca3ae070198a36e0701a8a34e0701b8a2ee0701c8a26e0701d8a1ee0701e8a18e0701fca10e070210a0ae070224a04e0702389fee0702509f8e0702689f2e0702809ece07029c9e6e0702b8a732778381c0b639e47dd8e0702fce7d1774381c0ca3a0438681071a040867efc19fbdc67ef319f3c067aed19e3a8676e819d398672e419c38c66ee119b380668e0199b81c0de299381c0dd298381c0dc297b81c0db296b81c0db295b81c0da295381c0da294381c0da293381c0da292381c0d9291381c0d928fb81c0da28eb81c0da28db81c0da28c381c0db28b381c0db289b81c0dc288381c0dc287381c0dd285b81c0dd284381c0de283381c0de281b80600e017eb805f6e117c3885eae3178b905dce51000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨192,200,256,272,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13220 :=
  Segment.checked (readColumns 128 0x6fb605c4e07034c9c6e0703409cae0703309cce0703249cee0703189d0e07030c9d2e0703049d4e0702f89d4e0702ec9d6e0702e49d6e0702d89d8e0702d09d8e0702c49d8e0702bc9dae0702b09d8e0702a89d8e0702a09d8e07029c9d6e0702949d6e07028c9d4e0702849d2e0702809d0e0702789cee0702749cce07026c9cae0702689c8e0702649c6e07025c9c0961702585ba9516da505b29416b24c5a693167a485949216224857c9215c2485609317b381c0d95225ce02e070354a16e070344a26e070338a34e07032ca40e070320a4ce070318a58e07030ca62e070300a6ce0702f8a76e0702eca7ee0702e4a88e0702dca90e0702d4a98e0702cca9ee0702c8aa6e0702c4aace0702c0ab2e0702c0abae0702bcabee0702bcac4e0702c0acae0702c0acee0702c4ad4e0702c4ad8e0702ccadae0702d4adee0702d8ae2e0702e0ae4e0702e8ae6e0702f0ae8e0702fcaeae070304aece07030caeee070318aeee070320af0e070328af0e070334af0e070340af0e070348aeee070354aeee070360aeee070368aece070374aeae01ba3946e6ea1b93bc6e0f51b7bec6db031b542dcee07034ced11275b81c0cb3b2c65dee070318ec51f79381c0c13afc95eae0702f8eb52b7c381c0bb3aacc9f4e0702e4e9d3a7eb81c0b737fb81c0b5281381c0b4282381c0b3283381c0b1284b81c0b0285b81c0af286b81c0ae287b81c0ad288b81c0ad28a381c0ac28b381c0ab28bb81c0aa28cb81c0aa28db81c0aa28e381c0aa28f381c0aa28fb81c0a9290b81c0aa291b81c0aa292b81c0aa2a34c658e0702a8e9f3399c5e2ee0702a92ab1a8d381c0aa3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13885 :=
  Segment.checked (readColumns 128 0x8b381c0a45219ce2ae070289446338ab81c0a05017ce28e0702793c5c38a381c09d4e964e26e07026d3656389381c0bd5ea693453488b81c0bc5e2613050488381c0bc5e25d2e4e487381c0bb5da592c4b486b81c0bb5da552a49485b81c0ba5d2512847484381c0bf5c114e0ce0703156e43381381c0cb5c104dfee07033d743f37d381c0d45e8f8de8e070361803c376381c0dd628ecd9a3a16b0e45be38171b81c037273b81c037275b81c037277381c036279381c03627ab81c03627c381c03627db81c03727fb81c037280b81c038282381c038283b81c039285381c03a286381c03c287381c03d288b81c03e289b81c04028ab81c04128bb81c04328cb81c04528db81c04728eb81c04a28f381c04c290381c04e290381c051290381c054290381c057290381c05a28fb81c05d28eb81c06128d381c06528bb81c06828a381c06c288b81c071287381c075285b81c07a284381c07e283381c083281b81c088280381c08e27f381c09327db81c09927c381c0a027b381c0a6279b81c0ae278381c0b5276b81c0bf29a481d2e070328e6f1619c4386710919c41066f0019bbf066cf919abd8668f4199bc8664f0198bb865eed1973b065aeb195ba8654e91943a064ce7192b9c646e7190b9863ee618eb98636e618cb9862ee718a39c622e8187ba4618ea184bac60cec1813b45fcef17cbcc400000000001b6d61703505c0d61703645c0de1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨192,200,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 12921 :=
  Segment.checked (readColumns 128 0x1bed21703385c4e07032c9c6e0703209c8e0703149cae0703089cce0702fc9cce0702f09cee0702e89cee0702dc9cee0702d49d0e0702c89d0e0702c09d0e0702b89d0e0702b09cee0702a89cee0702a09cce07029c9cce0702949cae07028c9c8e0702889c6e0702809c4e07027c9c09e1702705be9b16ea685b69916ca645ae9816a2605a29716725c59497162a5c57e9715c25c56498154a6c5ece070360a04e070350a16e070344a26e070338a36e07032ca42e070320a4ee070318a5ae07030ca64e070304a6ee0702fca78e0702f4a82e0702eca8ae0702e4a92e0702dca9ae0702d8aa2e0702d0aa8e0702ccab0e0702c8ab6e0702c8abce0702c8ac2e0702c4ac8e0702c8acee0702c8ad2e0702c8ad6e0702ccadae0702d0adee0702d8ae2e0702e0ae6e0702e8ae8e0702f0aeae0702f8aece070300aeee070308af0e070310af2e07031caf2e070324af4e07032caf4e070338af4e070340af4e07034caf2e070358af2e070360af2e07036caf0e070378aeee11bb3986eaeb1ba3c06e4f61b8bf46df041b6431cee070348ed51376381c0ca3b3c69e0e070314ec92079b81c0c13b0c99ece0702f4eb92c7cb81c0bb3abccdf6e0702e0ea13c7f381c0b6380381c0b4281b81c0b3282b81c0b1284381c0b0285381c0af286381c0ae287b81c0ad288b81c0ac289b81c0ab28ab81c0aa28bb81c0a928cb81c0a928db81c0a828eb81c0a828f381c0a828fb81c0a8290b81c0a8291b81c0a8292381c0a8293381c0a82a3ce254e0702a4ea3349a46230e0702a52af1b8db81c0a93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13656 :=
  Segment.checked (readColumns 128 0x8bb81c0a351994e2ce070285426138b381c09f4f974e2ae0702753a5a38a381c09c4e15ce26e0702693454389381c0bd5ea653251488b81c0bc5e25d2e4e488381c0bb5da592c4b487b81c0bb5da552a49486b81c0ba5d2512847485b81c0b85b910e12e0703016842383381c0c65a900e06e07032d6e3f37fb81c0cf5c8f4df4e070351783b37a381c0d85f8e8dd8e0703718a393660dc5aa3716f0d85c6e0700d49cee0700d49d4e0700d09dce0700d09e2e0700d09e8e0700d09f0e0700d09f6e0700d49fce0700d4a02e0700d8a06e0700d8a0ce0700dca10e0700e0a16e0700e4a1ae0700eca1ee0700f0a24e0700f8a28e0700fca2ce070104a2ee07010ca32e070114a36e070120a38e070128a3ae070130a3ae07013ca3ae070148a3ae070154a38e070160a38e070170a34e07017ca2ee07018ca2ae07019ca24e0701aca1ee0701bca1ae0701cca14e0701e0a10e0701f4a0ae070208a06e07021ca00e0702349fce0702489f6e0702609f2e07027c9eee0702949e8e0702b49e2e0702d49dce0702f89d2e070324a651c19a4506690f19a42866905199c04664fe1993ec662f91983dc65ef51973cc658f2195bc4654ef1943b864eee192bb4648ec1913b0642eb18fbac63aeb18dbac632eb18bbac62aeb1893ac61eec1863b4612ee1833bc606f017fbc840000000000001b6d51703505c0d51703605c0de1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨192,200,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 12707 :=
  Segment.checked (readColumns 128 0x6cb305b8c716f30c5c0bf1702f05c4e0702e49c6e0702d89c6e0702cc9c6e0702c49c8e0702bc9c8e0702b49c6e0702ac9c6e0702a49c6e07029c9c6e0702949c4e07028c9c0a11702805c09e16fa745ba9b16e2685b49916c2645aa98169a5c5a09716625858e961612545769515b25455c9617b381c0d9280b81c0d5285381c0d2289381c0cf28cb81c0cc290381c0c9293381c0c6296381c0c3298b81c0bf29bb81c0bc29db81c0b92a0381c0b72a2381c0b42a4381c0b22a6381c0b02a8381c0af2aa381c0ad2abb81c0ac2ad381c0ac2aeb81c0ab2b0381c0ab2b1b81c0ab2b3381c0ac2b4381c0ac2b5b81c0ad2b6b81c0af2b7b81c0b02b8381c0b22b9381c0b42ba381c0b72bab81c0b92bb381c0bb2bbb81c0bd2bc381c0c02bcb81c0c22bcb81c0c52bd381c0c72bd381c0ca2bd381c0cd2bd381c0cf2bd381c0d22bd381c0d52bcb81c0d82bcb81c0db2bc381c0de2bbb886ece71babb06e8f21b9be46e3001b7c25cce070348edb1075b81c0ca3b5459dce070310ed11b78b81c0c03b2c85e8e0702f0ec3267bb81c0b93af4b1f4e0702d8eb3317e381c0b43a9ce1fce0702c8e02e0702c4a06e0702bca0ae0702b8a0ee0702b4a12e0702b0a16e0702aca1ae0702a8a1ee0702a8a22e0702a4a26e0702a0a2ae0702a0a2ee07029ca30e07029ca32e07029ca34e0702a0a36e0702a0a38e0702a4a38e0702a8a38e0702a8a38e0702aca38e0702b0a95398eb81c0ac3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 14382 :=
  Segment.checked (readColumns 128 0x226e07028d1e6e389381c0a44a9a4e22e0702953465388b81c0a54f984e20e070299485e387b81c0bf5fab95ca6532753a5a687381c0ab5515ce1ae0702c15454386381c0b455948e16e0702e1584f384b81c0bc57130e10e0703055e4a383381c0c558920e06e0703256646380381c0cd5a910dfae070345704237cb81c0d55d904de6e0703617e3f376381c0dd628f8d983c16a8ec5bc3b171381c03a273381c039274b81c039276b81c038278381c038279b81c03827b381c03827cb81c03827e381c03927fb81c039281381c03a282381c03b283b81c03c284b81c03d285b81c03e287381c03f288381c041289381c04228a381c04428b381c04628c381c04828cb81c04a28db81c04c28e381c04f28eb81c05228eb81c05428eb81c05728e381c05a28e381c05e28db81c06128cb81c06528c381c06828b381c06c28a381c070288381c074286b81c079285381c07e283b81c083282381c088280b81c08d27fb81c09327e381c09927cb81c09f27b381c0a627a381c0ad278b81c0b529bc95dae0702f8e751b74b81c0ca39ec4867b0b19ec1867b0019ebf0678f719dbd0676f119d3b8672ec19c3a866ee819b39866ae519a38c666e2198b84660e019738065ae070378a56e070378a54e070374a50e070374a4ce070370a4ae070370a46e070370a42e070370a3ce070370a38e070370a34e070370a2ee070374a2ae070374a24e070374a20e070378a1ae070378a16e018438060ae0181b80600e017eb845f6e217c38c5eae31793905dce51000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨192,200,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12401 :=
  Segment.checked (readColumns 128 0x6b3205b2c316dafc5b8bc16eae45bab616f2d05bcb216f2bc5bcad16eaac5baa916eaa05b8a616da905b4a316ca845b0a016b27c5a89e1692745a09d166a705949c16326c5829b15da6c56a9c15727041ece070360a04e070350a16e070344a26e070338a34e070330a42e070324a4ee070318a5ae07030ca66e070300a70e0702f4a7ae0702eca82e0702e4a8ce0702d8a94e0702d4a9ce0702ccaa2e0702c4aaae0702c0ab2e0702bcab8e0702b8abee0702b8ac4e0702b8acae0702b8acee0702b8ad4e0702b8ad8e0702bcadee0702c0ae2e0702c8ae4e0702d0ae8e0702d8aece0702e0aeee0702e8af0e0702f0af2e0702fcaf4e070304af6e07030caf6e070318af8e070320af8e07032caf8e070338af8e070340af8e07034caf8e070358af6e070364af6e070370af4e01bcb8c6f0e81bbbb46ecf41babe86e7021b8c29cee070348edf1175b81c0ca3b645ddee070310ed51d79381c0bf3b3c89eae0702ecec7287c381c0b83afcb5f6e0702d8eb7337eb81c0b33aacee00e0702c4e04e0702c0a08e0702b8a0ee0702b4a12e0702b0a16e0702aca1ae0702a8a1ee0702a4a22e0702a0a26e0702a0a2ae07029ca2ee070298a32e070298a34e070294a36e070294a38e070298a3ae070298a3ce07029ca3ce0702a0a3ce0702a4a3ce0702a8a3ce0702a8a993c8f381c0ab3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14172 :=
  Segment.checked (readColumns 128 0x8a381c0a2469b0e26e0702912467389381c0a54b98ce22e070299365f388b81c0a84f96ce20e0702ad4458387b81c0ae52154e1ce0702c54c52386381c0b55413ce16e0702e5544d385381c0bd55928e10e0703055a48383381c0c557918e06e0703256244380b81c0cc5a108dfae0703416e4037cb81c0d45d0f8de8e0703617c3d376381c0dc620ecd963a16a0e45ba38171381c037273381c037274b81c036276381c036277b81c036279b81c03627b381c03627c381c03627db81c03727f381c037280b81c038281b81c038283381c039284381c03b285381c03c286381c03d287381c03f288381c040289381c04228a381c04428b381c04628bb81c04828cb81c04a28d381c04d28d381c05028d381c05328d381c05628cb81c05928cb81c05c28c381c05f28bb81c06328ab81c06728a381c06a289381c06f287b81c073286381c078284b81c07c283b81c081282381c087280b81c08c27fb81c09227e381c09827d381c09e27bb81c0a527a381c0ac278b81c0b4277381c0be29ac85d2e070324e731719d43c6750a19d4146750019cbf0672f819c3d466ef319bbc066cee19abb0668eb199ba4664e8198b9865ee519739065ae3195b88654e119438064ee0192b80646e0190b8063ee070378a3ae070378a36e070378a32e018b380628e0188b8061ee0186b80614e018438060ae1181384600e217eb885f6e317c38c5eae41793945dee51000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨192,200,288,304,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12976 :=
  Segment.checked (readColumns 128 0x1a6cf16d3185bcc11702f45c4e0702e49c4e0702d89c6e0702cc9c8e0702c49c8e0702b89cae0702b09cae0702a49cae07029c9cae0702949c8e07028c9c8e0702849c8e07027c9c6e0702749c4e07026c9c09a1702645bc9716ea585b69516c2505aa9316924859c911642445849015e23c56a9017ab81c0da56248e00e0703594496384b81c0d3288381c0cf28bb81c0cc28f381c0c9292381c0c6294b81c0c2297b81c0be29a381c0ba29cb81c0b529eb81c0b02a1381c0ab2a3381c0a72a5381c0a52a6b81c0a32a8b81c0a22aa381c0a12ac381c0a12adb81c0a12af381c0a22b0381c0a22b1b81c0a32b3381c0a42b4381c0a52b5381c0a72b6381c0a92b7381c0ab2b8381c0ae2b8b81c0b02b9381c0b32ba381c0b52bab81c0b82bb381c0ba2bbb81c0bd2bbb81c0c02bc381c0c22bc381c0c52bc381c0c82bcb81c0cb2bcb81c0ce2bc381c0d12bc381c0d42bc381c0d72bbb81c0da2bbb81c0de2bb3846eae71ba3b46e4f51b8bf06df0572b81c0d23b6c2dd2e070328ed71176b81c0c43b4c59e0e0702fcecd1a79b81c0bb3b1c7deae0702e0ec1237c381c0b53aeca1f4e0702c8eb32d7eb81c0b03aa4c9fee0702b8e9d3980b81c0ad381b81c0ac282b81c0ab283b81c0aa284381c0a9285381c0a9285b81c0a8286b81c0a8287381c0a8287b81c0a8288b81c0a8289381c0a8289b81c0a828a381c0a928ab81c0a928ab81c0aa28b381c0ab28ab81c0ac28ab81c0ae28ab81c0af28a381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14721 :=
  Segment.checked (readColumns 128 0x87b81c0ad287381c0af431e8e1ae0702c11c72386381c0b24a1b4e16e0702d13069385381c0b64e194e12e0702e13e61384381c0ba51978e0ee0702f14c5b383381c0bf54160e0ae0703095656382381c0c55714ce04e0703216051380381c0cb59938dfce07033d6c4c37db81c0d25c92cdeee0703597849379381c0d96011cdd6e0703758a463669105aa4316f1085c4e0701049cce0701049d2e0701009d8e0701009dee0700fc9e4e0700fc9eae0700fc9f0e0700fc9f6e0700fc9fce070100a02e070100a06e070104a0ce070108a10e07010ca16e070110a1ae070114a1ee070118a24e070120a28e070124a2ce07012ca30e070134a34e07013ca38e070144a3ae070150a3ce070158a3ce070164a3ee070170a3ee07017ca3ce070188a3ce070194a3ae0701a4a38e0701b0a34e0701c0a30e0701d0a2ae0701e0a24e0701f0a1ee070200a18e070214a0ee070228a08e07023ca00e0702549fae070268a6d327cb81c0a139e4a9ece07029ce7f2479b81c0ae3a0c79dee0702d8e871876381c0bf3a2449cee070328e8b0a1a340c68afd1a2bd868af11a23b4688e91a1b98684e41a0b84682e01a0381c0dd29fb81c0dc29eb81c0da29e381c0d929db81c0d729d381c0d629c381c0d529bb81c0d429b381c0d329a381c0d2299381c0d2298b81c0d1297b81c0d1296b81c0d0295b81c0d0294b81c0d0293b81c0d0292381c0d0291381c0d0290381c0d128eb81c0d128db81c0d228c381c0d328ab81c0d3289b81c0d4288381c0d5286b81c0d6285b81c0d7284381c0d8282b81c0d9281381c0da27fb81c0db27e381c0dc27cb81c0dd27b381c0de279b805e0e0176b805d0e0100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨192,200,304,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 12721 :=
  Segment.checked (readColumns 128 0x19cc716a2fc5acba16c2d85b4b316dac05b8ad16e2a85b8a816e2945b8a316da845b4a016ca785b09d16b26c5a89a168a6459c9816525c58a9615fa54574941592545eae0703694e9837fb81c0d6284381c0d3288381c0d028bb81c0cd28eb81c0ca291b81c0c7294b81c0c3297381c0c0299b81c0bc29c381c0b829eb81c0b42a0b81c0af2a3381c0aa2a5381c0a62a7381c0a22a8b81c09f2aab81c09e2ac381c09e2adb81c09e2af381c09e2b0b81c09f2b2381c0a02b3381c0a12b4b81c0a22b5b81c0a42b6b81c0a62b7b81c0a82b8b81c0ab2b9381c0ad2ba381c0b02bab81c0b22bb381c0b52bbb81c0b72bc381c0ba2bcb81c0bd2bcb81c0c02bd381c0c32bd381c0c62bdb81c0c92bdb81c0cc2bdb81c0cf2bdb81c0d22bd381c0d52bd381c0d92bcb81c0dc2bcb806f0e51bbbac6ecf31ba3ec6e70372b81c0d23b8c29d2e070324edf0f76b81c0c33b6c51e0e0702f8ed71879b81c0b93b4471ece0702d4ecd207cb81c0b23b1c8df8e0702bcebf277f381c0ad3ae4ae00e0702a8eb13081b81c0a93a94da0ae07029ce953e83b81c0a5384381c0a4285381c0a3285b81c0a3286b81c0a2287381c0a2287b81c0a2288381c0a2288b81c0a2289381c0a2289381c0a3289b81c0a4289b81c0a5289b81c0a7289b81c0a8289b81c0aa289b81c0ac289381c0ad289381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14686 :=
  Segment.checked (readColumns 128 0x220e0702bca1ce0702c4a18e0702cca14e0702d5067b384b81c0b7461c8e0ee0702e5246c383381c0bc4b1a0e0ae0702f93664382381c0c04f184e06e07030d445d381381c0c55296ce00e070321525837fb81c0ca56154dfae0703355e5337db81c0d059944df2e07034d6c4f37ab81c0d65d134de2e0703657e4b375381c0dd62124d984816a1185b8451701105c8e0701109cee07010c9d4e0701089dae0701089e0e0701089e6e0701089eae0701089f0e0701089f6e0701089fae070108a00e07010ca04e070110a08e070110a0ee070114a12e07011ca16e070120a1ae070124a1ee07012ca22e070130a26e070138a2ae070140a2ee070148a32e070154a32e07015ca34e070168a34e070174a34e070180a34e07018ca32e070198a32e0701a4a2ee0701b4a2ce0701c0a28e0701d0a24e0701e0a20e0701f0a1ae070204a14e070214a0ee070228a08e07023ca02e0702509fae070268a792c7d381c0a03a049dece07029ce852279b81c0ae3a2475e0e0702d8e8b1776381c0bf3a3441cee070328e8f091a4408690fb1a43d468eef1a3bac68ee71a339068ae11a2b80688e070374a86e07036ca84e070364a82e07035ca80e070354a7ee070350a7ce070348a7ae070344a76e070340a74e07033ca70e070338a6ee070334a6ae070330a68e07032ca64e070328a60e070328a5ce070324a58e070324a54e070324a4ee070328a4ae070328a44e070328a40e07032ca3ae07032ca36e070330a30e070334a2ae070338a26e070338a20e070340a1ae070344a14e070348a0ee07034ca08e070354a02e0703589fce0703609f6e0703689f0e07036c9e8e0703749e0e0703789d8e01743805c4e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨192,200,288,304,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 12689 :=
  Segment.checked (readColumns 128 0x1aac616cb005b6bc16eae45bcb616facc5beb01702b85c0ab1702a45c0a71702945bea316fa845bc9f16ea785b69c16d26c5b09a16b2645a898168a5c59a96164a585889515f250570941582545eae070365489a380381c0d5284b81c0d2288b81c0cf28c381c0cc28fb81c0c9292b81c0c6295381c0c3298381c0bf29ab81c0bc29d381c0b829fb81c0b42a1b81c0b02a3b81c0ac2a5b81c0aa2a7b81c0a82a9b81c0a62ab381c0a52acb81c0a52ae381c0a42afb81c0a52b1381c0a52b2b81c0a52b3b81c0a62b5381c0a72b6381c0a92b7381c0ab2b8381c0ad2b8b81c0af2b9b81c0b22ba381c0b42bb381c0b62bbb81c0b92bc381c0bc2bc381c0be2bcb81c0c12bd381c0c42bd381c0c62bd381c0c92bdb81c0cc2bdb81c0cf2bd381c0d22bd381c0d52bd381c0d82bcb81c0db2bc381c0de2bc38c6eee81bb3bc6e8f61b9bf86e30672b81c0d23b7c31d4e070328edb1276b81c0c43b5c5de0e0702fced11c79b81c0bb3b2c85ece0702dcec5257cb81c0b43afca9f6e0702c8eb72f7f381c0af3ab4d600e0702b8e9f3c81381c0ac382381c0ab283381c0aa284381c0a9285381c0a8285b81c0a7286b81c0a7287381c0a7288381c0a6288b81c0a6289b81c0a628a381c0a628ab81c0a628b381c0a728bb81c0a728bb81c0a828bb81c0a928bb81c0ab28bb81c0ac28b381c0ad28ab81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 14575 :=
  Segment.checked (readColumns 128 0x220e0702b0a1ee0702b50a77387381c0af461c0e1ae0702c5246a386381c0b34b198e16e0702d53462385381c0b74e97ce12e0702e5405c384381c0bc51964e0ee0702fd4c56383381c0c25494ce08e0703155851381381c0c857138e00e07032d624c37f381c0ce5a128df6e0703496e4837bb81c0d55d918de4e0703657e45375b81c0dd6210cd984216a1045ba40171381c03f272b81c03e274381c03e276381c03d277b81c03d279381c03d27ab81c03d27bb81c03d27d381c03d27eb81c03d280381c03e281381c03f282b81c03f283b81c040284b81c042286381c043287381c044288381c046289381c04728a381c04928b381c04b28c381c04d28cb81c04f28db81c05228db81c05428db81c05728e381c05a28db81c05d28db81c06028d381c06328cb81c06728c381c06a28b381c06e28a381c072289381c076288381c07a286b81c07f285381c084283381c089281b81c08e280381c09327e381c09927cb81c0a027b381c0a629d4a9e6e0702b4e7d2378381c0b53a0471d8e0702fce851574381c0ca3a1c34687061a1c00686fa1a1bd4684f01a13b4682ea1a039c680e419fb8867ce019eb81c0de29e381c0dd29db81c0dc29d381c0da29c381c0d929bb81c0d829b381c0d729a381c0d6299b81c0d5298b81c0d4298381c0d4297381c0d3296381c0d3295381c0d2294381c0d2293381c0d2292381c0d2290b81c0d328fb81c0d328eb81c0d328d381c0d428c381c0d428ab81c0d5289b81c0d6288381c0d6286b81c0d7285b81c0d8284381c0d9282b81c0da281381c0db27fb81c0db27eb81c0dc27d381c0dd27bb81c0de27a3805e2e0176b805d2e0100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨192,200,304,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 12414 :=
  Segment.checked (readColumns 128 0x67af05a2b8169ad05a8b116aab85aaab16aaa45aaa716a2945a6a31692885a0a016727c5969e1642745889c15fa6c5729b15a2685569c17ab81c0d9280381c0d5284b81c0d2288b81c0d028c381c0cd28f381c0ca292381c0c7295381c0c4297b81c0c129a381c0be29cb81c0ba29f381c0b62a1b81c0b22a3b81c0ae2a5b81c0aa2a7b81c0a72a9b81c0a32ab381c0a22ad381c0a12aeb81c0a12b0381c0a12b1b81c0a12b2b81c0a22b4381c0a32b5381c0a42b6b81c0a62b7b81c0a82b8b81c0aa2b9381c0ac2ba381c0af2bab81c0b12bbb81c0b42bc381c0b62bcb81c0b92bd381c0bb2bdb81c0be2bdb81c0c12be381c0c42be381c0c72beb81c0ca2beb81c0cd2beb81c0d02be381c0d32be381c0d62be381c0da2bdb81c0dd2bd3806f4e61bcbb46f0f41bb3f06eb0472b81c0d23b9c2dd4e070324ee31076b81c0c23b7c55e0e0702f4ed91a7a381c0b93b5479eee0702d4ecf227d381c0b23b2499f8e0702bcec32a7fb81c0ac3aecba02e0702a8eb33382381c0a83a9ce60ce070298e914484381c0a5384b81c0a3285b81c0a2286b81c0a2287381c0a1287b81c0a1288b81c0a0289381c0a0289b81c0a0289b81c0a128a381c0a228a381c0a328ab81c0a428ab81c0a528ab81c0a728ab81c0a828ab81c0aa28a381c0ab289b81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 14567 :=
  Segment.checked (readColumns 128 0x222e0702b8a1ee0702c0a1ae0702c8a16e0702d10677385381c0b6459bce10e0702e1206a383b81c0ba4a994e0ce0702f53261382b81c0bf4e978e06e070309405b381381c0c452160e02e07031d4e5537fb81c0ca5514cdfce0703355c5037db81c0d058938df2e07034d6a4c37ab81c0d65c928de2e0703657c48375b81c0dd6191cd96451699105b6431701085c8e0701049cee0701009d4e0701009d8e0700fc9dee0700fc9e4e0700fc9eae0700fc9eee0700fc9f4e0701009f8e0701009fee070104a02e070104a06e070108a0ae07010ca10e070110a14e070118a18e07011ca1ce070124a20e070128a22e070130a26e070138a2ae070140a2ce07014ca2ee070154a2ee070160a2ee07016ca2ee070178a2ee070184a2ce070190a2ae07019ca28e0701aca26e0701bca22e0701cca20e0701dca1ae0701eca16e0701fca12e070210a0ce070224a06e070238a00e07024c9fae0702649f4e07027ca732e7bb81c0a639f49de8e0702b4e812178381c0b53a1469dae0702f8e891374381c0ca3a2c2c68d041a33f868cf81a2bcc68aee1a2bac688e71a2390686e21a1380684e070374a82e070370a80e070368a7ee070360a7ce07035ca7ae070354a78e070350a74e07034ca72e070344a6ee070340a6ce07033ca68e070338a66e070338a62e070334a5ee070330a5ae070330a56e070330a52e070330a4ee070330a48e070330a44e070330a40e070334a3ae070334a36e070338a30e070338a2ae07033ca26e070340a20e070344a1ae070348a14e07034ca0ee070350a08e070358a02e07035c9fce0703649f6e0703689f0e07036c9e8e0703749e2e0703789dae01743805c4e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨192,200,288,304,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 12374 :=
  Segment.checked (readColumns 128 0x68b0c5a8be16b2e85aeb716c2d05b2b116cabc5b2ac16caa85b2a816ca985b0a416ba8c5aca116a2805a69f168a7859c9d165a705909b161a6c57c9b15c2685649a1542785ece070364a02e070354a14e070348a24e07033ca32e070330a40e070324a4ce07031ca58e070310a62e070300a6ce0702f4a76e0702e8a80e0702d8a88e0702cca92e0702bca9ae0702b4aa0e0702acaa8e0702a8ab0e0702a4ab6e0702a0abce07029cac2e07029cac8e07029cacee0702a0ad2e0702a0ad8e0702a4adce0702acae0e0702b4ae4e0702bcae6e0702c4aeae0702ccaece0702d4af0e0702e0af2e0702e8af4e0702f4af4e0702fcaf6e070308af8e070314af8e07031caf8e070328af8e070334af8e070340af8e07034caf8e070358af8e070364af6e070370af4e01bd3906f2e91bbbc06ecf71babfc6e70773381c0d23b8c39d4e070324edf1477381c0c33b6465e2e0702f8ed51e7a381c0ba3b3c8deee0702dcec9277d381c0b43b04b1f8e0702c4eb9317fb81c0af3abcde02e0702b4ea13f81b81c0ab382b81c0aa283b81c0a9284b81c0a8285b81c0a7286b81c0a6287381c0a6288381c0a5289381c0a5289b81c0a528ab81c0a428b381c0a428bb81c0a528c381c0a528cb81c0a528cb81c0a628cb81c0a828cb81c0a928c381c0aa28c381c0ac28bb81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 14439 :=
  Segment.checked (readColumns 128 0x89381c0aa288381c0ac419d4e1ee0702b9146d387381c0b0481a0e1ae0702c92864386381c0b44c180e16e0702d9365c385381c0b94f164e10e0702ed4456383b81c0be5214ce0ce0703054e51382381c0c455138e06e07031d5a4c380b81c0cb58128dfce070339664837db81c0d25b118deee0703557444379381c0d95f108dd6e07037188413658fc5a83e16e0f45c03c172b81c03c274381c03b275b81c03b277381c03a278b81c03a27a381c03a27bb81c03a27cb81c03b27e381c03b27fb81c03c280b81c03c282381c03d283381c03e284381c03f285381c041286381c042287381c043288381c045289381c04728a381c04928ab81c04b28bb81c04d28c381c05028cb81c05228cb81c05528cb81c05828cb81c05b28c381c05e28bb81c06228b381c06528ab81c06928a381c06d289381c070288381c075287381c079285b81c07d284b81c082282b81c087281381c08d27fb81c09227eb81c09827d381c09f27bb81c0a527a381c0ad29c4a9e2e0702d4e792176b81c0be39f465d2e070328e81101a0c24683031a0bf8680f81a03d0680f119fbb467ceb19f3a067ae619e390676e219d380672e019c381c0dd29bb81c0dc29b381c0db29a381c0da299b81c0d9299381c0d8298381c0d7297381c0d6296b81c0d6295b81c0d5294b81c0d5293b81c0d5292b81c0d5291b81c0d5290b81c0d528f381c0d528e381c0d528d381c0d628bb81c0d628ab81c0d6289381c0d7288381c0d8286b81c0d8285b81c0d9284381c0da282b81c0da281381c0db280381c0dc27eb81c0dd27d381c0dd27bb81c0de27a3805e2e0176b805d2e0100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨192,200,304,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 12108 :=
  Segment.checked (readColumns 128 0x62af8594b81662d059ab0166ab8598ac165aa8594a9164a9c58ea6162294580a415e29056ca4157a94401eae070364a02e070354a14e070348a22e07033ca32e070334a3ee070328a4ae07031ca56e070314a62e070308a6ce0702fca76e0702f0a7ee0702e0a88e0702d4a90e0702c4a9ae0702b8aa2e0702a8aa8e07029cab0e070294ab6e070290abce070290ac2e070290ac8e070290acee070290ad4e070294ad8e070298adce0702a0ae2e0702a8ae4e0702b0ae8e0702b8aece0702c0aeee0702c8af2e0702d4af4e0702dcaf6e0702e8af8e0702f4afae0702fcafae070308afce070314afce070320afce07032cafee070338afce070344afce070350afce07035cafce070368afae070378af8e21bdb9c6f4ee1bcbd86f0fd1bb419cae070344eeb0c75381c0c83b9c49dce070308ee11778b81c0bd3b746de8e0702e0ed91f7bb81c0b43b4c91f4e0702c4ecd287eb81c0ae3b14b200e0702acebf3181381c0a93ad4da08e07029cea93c83b81c0a5384b81c0a4285b81c0a3286381c0a2287381c0a1287b81c0a0288b81c0a0289381c09f289b81c09f28a381c09f28ab81c09f28b381c0a028b381c0a128bb81c0a228bb81c0a328bb81c0a528bb81c0a728b381c0a828b381c0aa28ab81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 14464 :=
  Segment.checked (readColumns 128 0x226e0702b0a22e0702b8a1ee0702c0a1ae0702c90473385b81c0b5451b0e14e0702dd1e67384381c0b94998ce0ee0702f12e5f382b81c0be4d96ce08e0703053e58381b81c0c451154e02e0703194c53380381c0c954940dfce070331584e37e381c0cf5812cdf2e070349684937b381c0d55c120de2e0703657a46375b81c0dc61910d94431691045b4401700fc5c6e0700fc9cce0700f89d2e0700f49d8e0700f49dee0700f49e2e0700f49e8e0700f49ece0700f49f2e0700f49f6e0700f89fce0700f8a00e0700fca04e070100a08e070104a0ce070108a10e07010ca14e070114a18e070118a1ce070120a20e070128a22e070130a26e070138a28e070144a28e07014ca2ae070158a2ae070164a2ae070170a28e07017ca28e070188a26e070198a24e0701a4a22e0701b4a1ee0701c4a1ce0701d4a18e0701e4a14e0701f8a10e07020ca0ae07021ca06e070234a00e0702489fae0702609f4e0702789eee070294a6b307a381c0ac39e499e2e0702d0e7f1e76b81c0be3a0c5dd2e070324e870e1a1c20687021a1bf0686f61a1bc8686ee1a13ac684e81a0b94682e31a038067ee070378a7ce070374a7ae07036ca78e070364a76e070360a74e07035ca72e070354a70e070350a6ce07034ca6ae070348a66e070344a64e070340a60e070340a5ee07033ca5ae070338a56e070338a50e070338a4ce070338a48e070338a44e070338a3ee07033ca3ae07033ca34e07033ca30e070340a2ae070340a26e070344a20e070348a1ae07034ca14e070350a0ee070354a0ae070358a04e0703609fee0703649f6e0703689f0e0703709eae0703749e2e0703789dae01743805c4e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨192,200,288,304,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 12035 :=
  Segment.checked (readColumns 128 0x65afc59cbb1682dc5a2b4168ac45a2af168ab05a2aa1682a459ea7167298598a516529058ea316228c580a215da8c568a3155a98401ece070360a02e070350a16e070344a26e07033ca34e070330a42e070324a4ee07031ca5ae070310a64e070304a6ee0702f8a78e0702eca82e0702e0a8ce0702d4a94e0702c8a9ce0702c0aa4e0702b8aace0702b4ab2e0702b0ab8e0702acac0e0702a8ac6e0702a8acce0702a8ad0e0702a8ad6e0702a8adae0702acae0e0702b4ae4e0702b8ae6e0702c0aeae0702c8aeee0702d0af0e0702dcaf2e0702e4af6e0702ecaf6e0702f8af8e070300afae07030cafce070318afce070320afce07032cafce070338afce070344afce070350afce07035cafce070368afae070374af8e01bdb946f4eb1bcbc46f0f81bbc006eb0873381c0d23b9c3dd6e070324ee31577381c0c33b7469e4e0702f8ed91f7ab81c0b93b4c91f0e0702d8ecb297db81c0b33b14b9fae0702c0ebd3380381c0ae3ac4e604e0702b0ea14282381c0aa383b81c0a9284b81c0a8285b81c0a7286b81c0a6287381c0a5288381c0a4289381c0a4289b81c0a328ab81c0a328b381c0a328c381c0a328cb81c0a328d381c0a328d381c0a428db81c0a528db81c0a628d381c0a728d381c0a928cb81c0aa28c381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 14322 :=
  Segment.checked (readColumns 128 0x89b81c0a9289381c0ab411c8e20e0702b1126b387b81c0ae47198e1ce0702c52461386b81c0b34b174e16e0702d5325a385381c0b84e95ce12e0702ed4054384381c0be51944e0ce0703054a4e382b81c0c454130e06e07031d5649380b81c0ca5711cdfce070339624537db81c0d15a90cdf0e0703557241379b81c0d85e900dd6e070371863e3658f45a63c16d8ec5c03a172381c039273b81c039275381c038276b81c038278381c038279b81c03827b381c03827cb81c03827db81c03927f381c039280381c03a281381c03b282b81c03c283b81c03d284b81c03e285b81c040286b81c041287b81c043288381c045289381c04728a381c04928ab81c04b28b381c04e28b381c05028b381c05328b381c05628b381c05928b381c05c28ab81c06028a381c063289b81c067289381c06b288381c06f287381c073286381c077285381c07c284381c081282b81c086281381c08b280381c09127eb81c09727d381c09e27bb81c0a427a381c0ac278b81c0b429b49ddce0702f4e751d74b81c0c939ec5067d0d19f41c67d0219f3f467cf819ebd067af119e3b8678ec19dba8674e719cb94670e419bb8866ce019ab80668e070378a66e070374a64e070370a60e07036ca5ee070368a5ae070364a58e070364a54e070360a50e07035ca4ee07035ca48e07035ca44e07035ca40e07035ca3ce07035ca38e07035ca32e07035ca2ee070360a28e070360a24e070360a20e070364a1ae070364a14e070368a10e070368a0ae07036ca06e070370a00e0703709fae0703749f4e0703789eee0703789e8e0178b805dce0174b805c4e010000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨192,200,304,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 11799 :=
  Segment.checked (readColumns 128 0x7b381c0d8280b81c0d4285381c0d1289381c0cf28cb81c0cc290381c0ca293381c0c8296381c0c5299381c0c329bb81c0c029e381c0bd2a0b81c0ba2a2b81c0b72a5381c0b42a7381c0b12a9381c0ae2ab381c0ab2ad381c0a82aeb81c0a72b0381c0a72b1b81c0a62b3381c0a62b4b81c0a72b5b81c0a72b7381c0a82b8381c0a92b9381c0ab2ba381c0ad2bb381c0af2bc381c0b12bcb81c0b42bdb81c0b62be381c0b92beb81c0bb2bf381c0be2bfb81c0c02bfb81c0c32c0381c0c62c0381c0c92c0381c0cc2c0381c0cf2c0381c0d22c0381c0d52c0381c0d82bfb81c0db2bfb806fce31beba46f8ef1bdbdc6f4fe1bc41dcce070344eed0d75b81c0c83ba44ddce070308ee51879381c0bc3b8475eae0702e0edb217c381c0b43b5499f6e0702c0ecf2a7f381c0ad3b24ba00e0702acec13381b81c0a93adce20ae07029ceab3f84381c0a5385381c0a3286381c0a2287381c0a1287b81c0a0288b81c09f289381c09f28a381c09e28ab81c09e28b381c09e28bb81c09e28c381c09f28c381c09f28cb81c0a028cb81c0a128c381c0a328c381c0a528c381c0a728bb81c0a828b381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 14362 :=
  Segment.checked (readColumns 128 0x228e0702aca24e0702b4a20e0702bca1ce0702c50270386381c0b3441a4e16e0702d91a64384b81c0b849180e10e0702ed2c5c383381c0bd4d164e0ae0703013a56381b81c0c35094ce04e0703194850380381c0c854138dfce07032d564b37e381c0cf57924df2e070349664737b381c0d55b914de4e0703617843375b81c0dc61108d92401688fc5b23e16f8f45c6e0700f09cce0700ec9d0e0700ec9d6e0700ec9dce0700e89e2e0700e89e6e0700e89ece0700e89f0e0700ec9f4e0700ec9fae0700f09fee0700f4a02e0700f8a06e0700fca0ae070100a0ee070104a12e07010ca16e070110a18e070118a1ce070120a1ee070128a22e070130a24e07013ca24e070144a26e070150a26e07015ca26e070168a24e070174a24e070184a22e070190a20e0701a0a1ee0701b0a1ce0701bca18e0701d0a16e0701e0a12e0701f0a0ee070204a0ae070218a04e07022ca00e0702449fae07025c9f6e0702749f0e0702909eae0702ac9e4e0702d0a772377381c0bd39f46dd2e070324e81121a0c2c683051a0bfc682fa1a0bd4682f21a03b8680eb19fba467ee619f39067ce219eb80678e070378a76e070370a74e07036ca72e070364a70e070360a6ee07035ca6ae070358a68e070354a64e070350a62e07034ca5ee070348a5ce070344a58e070344a54e070340a50e070340a4ce070340a46e070340a42e070340a3ee070340a38e070344a34e070344a30e070344a2ae070348a24e07034ca20e07034ca1ae070350a14e070354a10e070358a0ae07035ca04e0703609fee0703649f8e07036c9f0e0703709eae0703749e2e0703789dae01743805c4e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨192,200,256,320,81920,98304⟩ := (cutB 288 (cutF 90112 (cutB 272 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutB 272 (cutF 94208 b4_ok b5_ok) (cutF 94208 b6_ok b7_ok))) (cutF 90112 (cutF 86016 (cutB 304 b8_ok b9_ok) (cutB 304 b10_ok b11_ok)) (cutF 94208 (cutB 304 b12_ok b13_ok) (cutB 304 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
