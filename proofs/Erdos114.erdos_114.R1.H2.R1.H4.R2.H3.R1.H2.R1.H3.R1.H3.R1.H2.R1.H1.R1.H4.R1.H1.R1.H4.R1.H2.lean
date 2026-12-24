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
def b0 : Box := ⟨200,208,256,272,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13639 :=
  Segment.checked (readColumns 128 0x1c6e0703589cae07034c9cce07033c9d0e0703309d2e0703249d6e0703189d8e07030c9dae0703009dce0702f89dee0702ec9dee0702e09e0e0702d89e2e0702cc9e2e0702c09e4e0702b89e4e0702ac9e6e0702a49e6e0702989e6e0702909e4e0702889e4e0702849e2e07027c9e2e0702749e0e07026c9dee0702649dce0702609dae0702589d8e0702549d6e07024c9d4e0702489d0e0702449cee0702409cae07023c9c6e0702389c08d16fa305b88c16ca2c5aa8b168a285968a16222457c891733816c8a27c381c0d95722ce04e0703554c8d385b81c0d14fa44e26e070338a32e07032ca40e07031ca4ce07030ca56e070300a60e0702f4a6ae0702e4a74e0702d8a7ce0702cca84e0702c0a8ce0702b8a94e0702b0a9ce0702acaa2e0702a8aa8e0702a4aaee0702a4ab4e0702a4abae0702a4ac0e0702a4ac4e0702a8acae0702acacee0702b0ad2e0702b8ad6e0702c0adae0702c8adce0702d0ae0e0702d8ae2e0702e4ae4e0702ecae6e0702f8ae8e070300ae8e070308aeae070314aeae070320aeae070328aeae070334aeae070340aeae070348aeae070354ae8e070360ae6e07036cae6e070378ae4e11b8b986deec1b73c86daf91b5c006d30873b81c0d13b343dd4e07032cec91576b81c0c63b0c6de0e070308ebd2079b81c0bf3ad495ece0702f0ead2b7c381c0ba3a84c9f4e0702e0e8f3c7eb81c0b737fb81c0b5280b81c0b4281b81c0b3282b81c0b3283b81c0b2284b81c0b1285b81c0b0287381c0af288381c0af288b81c0ae289b81c0ad28ab81c0ad28bb81c0ac28c381c0ac28cb81c0ac28d381c0ac28e381c0ac28eb81c0ac28f381c0ac290381c0ac2a3cb65b2693482411389b81c0ac6) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 14386 :=
  Segment.checked (readColumns 128 0x8a381c0aa5523d1e7348a381c0a7539b8e26e0702954a6a389b81c0a351998e26e0702854262389381c0a05017ce24e0702793c5c388b81c0bf5fa753a59488381c0be5f26d3656487b81c0bd5ea693454486b81c0bd5ea653251486381c0bc5e261304f485381c0bc5e2a954974b93560ee070309704b382381c0c75c124e02e070331744737eb81c0d15e114df0e0703557c43379381c0d961108dd4e0703798e413679005b03f1700f85c8e0700f49d0e0700f49d8e0700f09dee0700f09e6e0700f09ece0700f09f2e0700f09fae0700f0a00e0700f4a06e0700f4a0ce0700f8a10e0700fca16e070100a1ce070104a20e070108a26e07010ca2ae070114a2ee07011ca34e070120a38e070128a3ce070130a40e070138a44e070144a48e07014ca48e070158a4ae070164a4ae070170a4ae07017ca4ae070188a4ae070194a46e0701a4a3ee0701b0a36e0701c0a2ee0701d4a26e0701e4a1ee0701f4a16e070208a0ee07021ca08e070230a00e0702449fae07025c9f4e0702749eee07028c9e8e0702a4a672d78b81c0b139cc8ddce0702e0e771c75b81c0c239ec51cce070338e7d0b19f41467cff19ebe867af519e3c4676ee19d3b0672e919c39c66ee619ab90668e3199b84662e019838065ce0196381c0de295b81c0de294b81c0dd293b81c0dd292b81c0dd291b81c0dd290b81c0dd28fb81c0dd28eb81c0dd28d381c0de28c381c0de28ab80624e0187b8061ae118538860ee3181b94600e617e3a05f0eb100000000000703645c0db1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨200,208,256,272,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13371 :=
  Segment.checked (readColumns 128 0x7035c5c4e07034c9c8e07033c9cae0703309cee0703249d0e0703189d2e07030c9d4e0703009d6e0702f89d8e0702ec9d8e0702e09dae0702d89dae0702cc9dce0702c09dce0702b89dee0702b09dee0702a49dee07029c9dce0702949dce07028c9dae0702849dae0702809d8e0702789d8e0702709d6e07026c9d4e0702649d2e0702609d0e0702589cce0702549cae0702509c8e07024c9c4e0702489c09116f2405b69016c23c5aa8e168a385988e163a345808d15d2345cce0592389f0e0703615290381b81c0d44fa54e18e070344a26e070338a34e07032ca42e07031ca4ee070310a58e070304a62e0702f8a6ce0702eca76e0702e0a7ee0702d8a88e0702cca90e0702c4a96e0702c0a9ee0702b8aa6e0702b4aace0702b0ab2e0702b0ab8e0702b0abee0702b0ac4e0702b0ac8e0702b0acee0702b4ad2e0702b8ad6e0702c0adae0702c8adee0702d0ae0e0702d8ae4e0702e0ae6e0702e8ae8e0702f0aeae0702fcaece070304aece070310aeee070318aeee070324aeee07032caeee070338aeee070344aeee07034caeee070358aece070364aece070370aeae01ba3886e6e71b93b46e0f31b7be86db021b5c29cee070344ed11075b81c0ca3b3459dce070314ec71c78b81c0c13b0489e8e0702f8eb9277bb81c0bb3ac4b5f2e0702e4ea5347db81c0b73a44fdfce0702d8e00e0702d0a04e0702cca0ae0702c8a0ee0702c4a12e0702c0a16e0702bca1ae0702bca1ee0702b8a22e0702b4a26e0702b0a2ae0702b0a2ee0702aca30e0702a8a34e0702a8a36e0702a8a38e0702a8a3ae0702aca3ce0702aca3ee0702aca42e0702aca913092381c0ab3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 14176 :=
  Segment.checked (readColumns 128 0x22ae0702a5528d469c5228e0702994c6c38a381c0a4521a0e28e0702894464389b81c0a050180e26e07027d3e5d389381c0bf5fa753a5a488b81c0be5f2713857488381c0bd5ea693454487b81c0bd5ea653251486b81c0bc5e261304f486381c0bc5e2a954974b935614e0702f56a4a383b81c0c35a920e0ae0703216c46380b81c0cc5c110dfae070345744337cb81c0d55e904de6e0703658240375381c0de630f8d9c3d16c0f05c03c172381c03b274381c03a275b81c03a277b81c03a279381c03a27ab81c03a27cb81c03a27e381c03a27fb81c03a281381c03b282b81c03c283b81c03d285381c03e286381c03f287b81c040288b81c04128a381c04328b381c04428c381c04628d381c04828e381c04a28f381c04c290381c04f290b81c051290b81c054291381c057291381c05a291381c05d290b81c060290381c06328f381c06728db81c06b28bb81c06f28a381c073288381c077286b81c07c284b81c081283381c085281b81c08b280381c09027eb81c09627d381c09c27c381c0a227ab81c0a8279381c0b0277b81c0b829bc85d8e070304e731873b81c0cd39dc3c6770919dc0c674fe19d3e4672f519c3c8670f019b3b866aec19a3a8666e819939c660e6197b9065ce319638c654e2194b8464ee1192b80646e0190b8063ee018eb80636e018cb8062ce118a388622e218738c616e418439460ae71813a05fcea17d3b05eaef100000000000703645c0db1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨200,208,272,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13251 :=
  Segment.checked (readColumns 128 0x1b6d116fb2c5c0c7171b81c0c3272b81c0c0273381c0bd273b81c0ba274381c0b7274b81c0b4275381c0b1275381c0ae275b81c0ac275b81c0aa275b81c0a7275b81c0a5275381c0a3275381c0a1275381c09f274b81c09e274b81c09c274381c09a273b81c099273381c097272b81c096272381c094271381c0932702485be9116e2405b48f16ba3c5a68e167a345928d1612305788c1733816a8c27bb81c0d956238e04e0703554891385b81c0d2289381c0ce28cb81c0cb28fb81c0c8292b81c0c4295b81c0c0298381c0bc29ab81c0b829d381c0b329f381c0b02a1b81c0ad2a3b81c0aa2a5381c0a82a7381c0a62a9381c0a52aab81c0a42ac381c0a42adb81c0a42af381c0a52b0b81c0a52b1b81c0a62b3381c0a72b4381c0a82b5381c0aa2b6381c0ac2b7381c0ae2b8381c0b02b8b81c0b32b9381c0b52ba381c0b72bab81c0ba2bab81c0bd2bb381c0bf2bbb81c0c22bbb81c0c42bc381c0c72bc381c0ca2bc381c0cd2bc381c0d02bbb81c0d32bbb81c0d62bbb81c0d92bb381c0dc2bab806e8e31b9ba46e4f01b8bdc6defe1b6c19cce070344ed70d75381c0ca3b4c49dae070310ecd1878381c0c03b1c71e6e0702f0ec1217ab81c0b93aec99f0e0702dceb32b7d381c0b53aa4c1fae0702cce9d377fb81c0b2380b81c0b0281b81c0af282b81c0ae283b81c0ae284381c0ad285381c0ad286381c0ac286b81c0ac287b81c0ab288b81c0ab289b81c0aa28a381c0aa28ab81c0aa28b381c0aa28bb81c0ab28c381c0ab28bb81c0ac28bb81c0ad28bb81c0ae28bb81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 14579 :=
  Segment.checked (readColumns 128 0x222e0702a4a20e0702a91279387b81c0ac481c8e1ee0702b52c6d387381c0ae4d1a4e1ce0702c13c65386b81c0b151184e18e0702d14a5e385b81c0b65416ce16e0702e55458384b81c0bc56154e10e0703015c53383381c0c358140e08e07031d644e381381c0cb5a130dfee0703396e4a37e381c0d25d120deee0703597a47379381c0da60914dd4e0703798c443671085ae411701045c6e0701009cee0700fc9d4e0700fc9dce0700f89e2e0700f89e8e0700f89eee0700f89f4e0700f89fae0700fca00e0700fca06e070100a0ce070100a10e070104a16e070108a1ae07010ca20e070114a24e070118a28e070120a2ce070124a30e07012ca36e070134a3ae07013ca3ce070144a40e070150a42e070158a42e070164a42e070170a42e07017ca42e070188a42e070198a40e0701a4a3ce0701b4a38e0701c0a34e0701d0a2ce0701e0a24e0701f4a1ae070204a12e070218a0ae07022ca04e0702449fce0702589f6e0702709f0e070288a6d2e7ab81c0a939dc99e4e0702c0e7d1f77381c0b83a0465d6e070304e831273381c0cd3a1424685031a13f4682f71a0bc8680ee1a03ac67ee819f39467ae319e384676e019d381c0de29c381c0dd29bb81c0dc29b381c0da29a381c0d9299b81c0d9298b81c0d8298381c0d7297381c0d7296381c0d6295b81c0d6294b81c0d5293b81c0d5292b81c0d5291b81c0d5290381c0d628f381c0d628db81c0d628cb81c0d728b381c0d828a381c0d8288b81c0d9287381c0da286381c0da284b81c0db283381c0dc281b81c0dd280381c0dd27f381c0de27db805f0e017ab805e4e1177b885d6e310000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨200,208,272,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12965 :=
  Segment.checked (readColumns 128 0x6c3405b8ca16fb145c0c1171381c0be271b81c0bb272381c0b8272b81c0b5273381c0b2273381c0af273381c0ad273381c0ab273381c0a9273381c0a7273381c0a5273381c0a3272b81c0a1272b81c09f272381c09e271b81c09c271381c09a2702645c09816f2585ba9516da545b09416b24c5a492167a485949116224457c9015ca405cce0582449f0e0703614c94381b81c0d5285b81c0d1289b81c0ce28d381c0cb290381c0c8293381c0c5296381c0c1298b81c0be29bb81c0ba29db81c0b62a0381c0b32a2381c0b12a4381c0ae2a6381c0ac2a8381c0aa2a9b81c0a92abb81c0a82ad381c0a82aeb81c0a72b0381c0a72b1b81c0a82b2b81c0a82b4381c0a92b5381c0aa2b6381c0ac2b7381c0ae2b8381c0b02b8b81c0b22b9b81c0b42ba381c0b62bab81c0b92bb381c0bb2bbb81c0be2bc381c0c02bcb81c0c32bcb81c0c62bd381c0c82bd381c0cb2bd381c0ce2bd381c0d12bcb81c0d42bcb81c0d72bcb81c0da2bc381c0dd2bbb806ece51baba86e8f11b9be06e3001b7c21cce070344edb0e75b81c0c93b5c51dce070310ed11978b81c0bf3b2c79e8e0702f0ec5237b381c0b93afca1f2e0702d8eb72d7db81c0b43ab4cdfce0702c8ea13a80381c0b1381381c0af282381c0ae283381c0ad284381c0ad285381c0ac286381c0ab286b81c0ab287b81c0aa288b81c0aa289b81c0a928a381c0a928b381c0a828bb81c0a828c381c0a828cb81c0a928cb81c0aa28cb81c0ab28cb81c0ab28cb81c0ac28cb81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 14387 :=
  Segment.checked (readColumns 128 0x224e0702a0a22e0702a50e77388b81c0ab471c0e20e0702b1266b387b81c0ae4c198e1ce0702bd3662387381c0b14f97ce1ae0702d1445c386381c0b652964e16e0702e54e56385381c0bc5494ce10e0703015850383b81c0c357138e0ae07031d604c381381c0cb59928dfee0703396a4837e381c0d25c118deee0703597844379381c0d96010cdd4e0703758c413671005ac3f16f8f85c6e0700f49cce0700f49d4e0700f09dae0700f09e0e0700f09e6e0700f09ece0700f09f2e0700f09f8e0700f09fee0700f4a04e0700f4a08e0700f8a0ee0700fca12e070100a18e070104a1ce070108a20e070110a24e070114a2ae07011ca2ee070124a30e07012ca34e070134a38e07013ca3ae070148a3ce070150a3ce07015ca3ce070168a3ce070174a3ae070180a3ae070190a36e07019ca34e0701aca30e0701bca2ce0701cca26e0701dca1ee0701eca16e070200a10e070214a08e070228a02e07023c9fce0702549f6e07026c9f0e0702849eae0702a09e4e0702bca732577b81c0b739e475d8e070304e7d1573b81c0cd39fc3067f0619fc0067efb19fbd867cf219ebb867aec19e3a4676e719d394672e319c38466ee019ab80668e070374a66e070370a62e070370a60e07036ca5ce070368a5ae070368a56e070364a52e070364a4ee070360a4ce070360a48e070360a44e070360a3ee070360a3ae070360a34e070364a30e070364a2ae070368a26e070368a20e07036ca1ce07036ca16e070370a10e070370a0ce070374a06e070378a00e0703789fae017db805f0e017ab805e4e1177b885d8e310000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨200,208,256,272,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13085 :=
  Segment.checked (readColumns 128 0x1bed51703405c4e0703349c8e0703289cae07031c9cce0703109cee0703049cee0702f89d0e0702ec9d2e0702e49d2e0702d89d4e0702d09d4e0702c49d4e0702bc9d6e0702b09d4e0702a89d4e0702a09d4e0702989d2e0702949d2e07028c9d0e0702849d0e07027c9cee0702789cce0702709cae07026c9c8e0702689c6e0702609c0971702585bc9516e2505b49416ba4c5a893168a4859a921642485849115e24456c911733815a9327c381c0d850268e06e070350a18e070344a28e070338a36e07032ca44e070320a50e070314a5ae070308a66e0702fca6ee0702f4a78e0702e8a82e0702e0a8ae0702d8a92e0702d0a9ae0702c8aa2e0702c4aa8e0702c0ab0e0702bcab6e0702b8abce0702b8ac2e0702b8ac6e0702b8acce0702bcad2e0702bcad6e0702c0adae0702c8adee0702ccae0e0702d4ae4e0702dcae6e0702e4aeae0702ecaece0702f8aeee070300af0e070308af0e070314af2e07031caf2e070328af2e070330af2e07033caf2e070344af2e070350af2e07035caf0e070368af0e070374aeee01bb3906eae91ba3b86e4f51b8bec6df031b6c2dcee070344ed51276381c0ca3b4461dee070314ecb1e79381c0c13b148deae0702f4ebd297c381c0bb3accbdf4e0702e0ea9367eb81c0b63a5505fee0702d4e02e0702cca08e0702c8a0ce0702c4a10e0702c0a14e0702bca1ae0702b8a1ee0702b4a22e0702b0a26e0702aca2ae0702a8a2ee0702a8a32e0702a4a34e0702a4a36e0702a4a38e0702a4a3ce0702a4a3ee0702a4a3ee0702a4a40e0702a4a42e0702a8a953592381c0aa3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13953 :=
  Segment.checked (readColumns 128 0x8b381c0a854269348c461bd62ae0702954a88441a922ae07028d466638a381c0a150988e28e07027d3e5e389b81c0bf5fa793c5b489381c0be5f2713858488b81c0be5f26d3655488381c0bd5ea653252487b81c0bc5e2a954984c13d61ce0702f178aa5525d2e4d586381c0b959128e14e0702fd6448384381c0c459918e0ae0703216844381381c0cc5b108dfce070345724037cb81c0d55e0fcde6e070365803d375381c0dd630f0d9c3b16b8e85be39171b81c039273b81c038275b81c038277381c037278b81c03727ab81c03727c381c03827db81c03827f381c038280b81c039282381c039283381c03a284b81c03b285b81c03c287381c03e288381c03f289381c04128a381c04228b381c04428c381c04628d381c04828e381c04a28eb81c04d28f381c04f28fb81c05228fb81c05528fb81c05828f381c05b28eb81c05e28e381c06228d381c06528bb81c06928a381c06d288b81c071287381c076285b81c07a284381c07f282b81c084281b81c089280381c08f27eb81c09427db81c09a27c381c0a127ab81c0a8279b81c0af278381c0b7276381c0c029a475cee070334e6f1319c4346710819bc0c66efe19b3e866cf719abd0668f2199bc0664ee1983b465eeb1973a865ae9195ba0654e719439864ce6192b94646e5190b9063ee418eb90636e418cb9062ee418a394624e5187b98618e7184ba060ce9181ba8600ec17e3b45eef11000000000000703605c0db1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨200,208,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 12690 :=
  Segment.checked (readColumns 128 0x6bb245b6c416eb005bcbd1702e45c0b61702d05c0b1171381c0af271381c0ad271381c0ab2702a45c0a71702945c0a31702845bea016f2785ba9d16da6c5b49a16c2645ac9816a2605a29716725859496162a5857e9515ca5456695173381549727c381c0d8281b81c0d4286381c0d128a381c0ce28db81c0cb290b81c0c8293b81c0c5296b81c0c2299b81c0bf29c381c0bc29eb81c0b82a0b81c0b62a2b81c0b32a5381c0b12a6b81c0af2a8b81c0ad2aab81c0ac2ac381c0ab2adb81c0aa2afb81c0aa2b1381c0aa2b2381c0aa2b3b81c0aa2b4b81c0ab2b6381c0ac2b7381c0ae2b8381c0af2b9381c0b12b9b81c0b32bab81c0b62bb381c0b82bbb81c0ba2bc381c0bc2bcb81c0bf2bd381c0c12bdb81c0c42bdb81c0c72be381c0c92be381c0cc2be381c0cf2be381c0d22bdb81c0d42bdb81c0d72bdb81c0da2bd381c0dd2bcb846f0e61bbbb06ecf21babe46e7011b8c25cee070340edf0f75b81c0c93b6c55dce07030ced51b79381c0bf3b3c81e8e0702ecec9257bb81c0b83b0ca9f4e0702d8ebb2f7e381c0b33ac4d5fee0702c4ea33c80b81c0b0381b81c0ae283381c0ad284381c0ac285381c0ab285b81c0ab286b81c0aa287b81c0a9288b81c0a9289b81c0a828ab81c0a728b381c0a728c381c0a628cb81c0a628d381c0a728db81c0a728db81c0a828db81c0a928db81c0aa28d381c0ab28d381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 14213 :=
  Segment.checked (readColumns 128 0x228e07029ca26e0702a10875389381c0aa461b8e22e0702ad2268388381c0ad4a990e1ee0702bd3260387381c0b14e174e1ae0702d13e59386b81c0b651158e16e0702e54a53385381c0bc53944e12e070301544e383b81c0c356130e0ae07031d5c4a381381c0ca5891ce00e070339684537e381c0d25b910df0e0703557642379381c0d95f900dd4e0703758a3f3668f85ac3d16f0f05c4e0700ec9cce0700e89d2e0700e89d8e0700e89e0e0700e49e6e0700e49ece0700e49f2e0700e89f6e0700e89fce0700e8a02e0700eca06e0700f0a0ce0700f4a10e0700f8a14e0700fca1ae070100a1ee070108a22e07010ca26e070114a2ae07011ca2ce070124a30e07012ca34e070134a36e070140a36e07014ca36e070154a36e070160a36e07016ca34e07017ca32e070188a30e070198a2ee0701a4a2ae0701b4a26e0701c4a20e0701d4a1ae0701e8a14e0701fca0ee070210a08e070224a02e0702389fce0702509f6e0702689f0e0702809ece07029c9e6e0702b89e0e0702dca6f2376381c0c039d465cee070334e791019ec286790419e3fc678fa19e3d8676f219d3c0672ed19cbac670e919bb9c66ce519ab90666e2199384662e019838065ce070378a5ae070374a56e070374a52e070370a50e07036ca4ce07036ca48e07036ca44e07036ca40e070368a3ce07036ca38e07036ca32e07036ca2ee07036ca2ae070370a24e070370a20e070370a1ae070374a14e070374a10e070378a0ae070378a06e01803805fae017db805f0e017ab845e4e2177b8c5d8e310000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨200,208,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 12799 :=
  Segment.checked (readColumns 128 0x1b4d516f33c5c0cb1703205c4e0703149c6e0703089c6e0702fc9c8e0702f09cae0702e89cae0702dc9cce0702d49cce0702c89cce0702c09cce0702b89cce0702b09cae0702a89cae0702a09c8e0702989c8e0702949c6e07028c9c4e0702889c4e0702809c09f1702745bc9c16ea6c5b69a16ca645ae9816aa605a497167a5c598971642585849615e25c56c9715825c5cee0522749f2e07035ca08e07034ca1ae070340a2ae070334a38e070328a46e070320a52e070314a5ce070308a68e070300a72e0702f8a7ae0702f0a84e0702e8a8ce0702e0a94e0702d8a9ce0702d0aa4e0702ccaace0702c8ab2e0702c4ab8e0702c4abee0702c0ac4e0702c0acae0702c0ad0e0702c4ad4e0702c4adae0702c8adee0702ccae2e0702d4ae4e0702dcae8e0702e4aeae0702ecaeee0702f4af0e0702fcaf2e070304af4e07030caf4e070318af6e070320af6e070328af6e070334af6e070340af6e070348af6e070354af6e070360af4e070368af4e070374af2e01bc3946eeea1bb3c06e8f61b9bf06e3041b7c31d0e070340ed91376381c0c93b5465e0e070310ecf1f79b81c0c03b2495ece0702f4ec12a7cb81c0ba3adcc5f6e0702e0ead377f381c0b63a650e00e0702d0e06e0702c8a0ae0702c4a10e0702c0a14e0702bca18e0702b4a1ce0702b0a20e0702aca26e0702a8a2ae0702a8a2ee0702a4a32e0702a0a34e07029ca38e07029ca3ae07029ca3ce07029ca3ee07029ca40e07029ca42e0702a0a42e0702a0a44e0702a0a973992381c0a83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13700 :=
  Segment.checked (readColumns 128 0x8bb81c099499b4e2ee07029148954aa190c6858b381c0a25120d066448ab81c0a050180e28e0702793c5c38a381c0bf5fa753a59489b81c0be5f26d3656489381c0bd5eab1589a4d14d622e0702f178aa552613050587b81c0bc5e2a954974b93561ce0702d55c4a386381c0ba57120e14e0702fd5e46384381c0c458910e0ae0703216642381381c0cc5a900dfce070345703e37cb81c0d55d8f4de6e0703657e3b375381c0dd628e8d9a3916b0e05bc37171b81c036273b81c036275381c035276b81c035278b81c03527a381c03527bb81c03527d381c03627eb81c036280381c037281b81c037282b81c038284381c039285381c03a286381c03c287b81c03d288b81c03f289b81c04028ab81c04228b381c04428c381c04628d381c04828db81c04b28e381c04d28e381c05028e381c05328e381c05628db81c05928d381c05c28cb81c06028bb81c06428ab81c068289381c06c287b81c070286b81c074285381c079283b81c07e282b81c083281381c088280381c08e27eb81c09327db81c09927c381c0a027b381c0a7279b81c0ae278381c0b6276b81c0c0274381c0cc2994646671219a43466708199c0c666ff1993f0662f9198bdc660f5197bcc65af11963c0656ef1953b8650ed193bb064aeb1923a8644ea190ba463ee918eba4636e818cba062ee818aba4624e91883a861aea1853ac60eec1823b4602ee17ebc040000000000001b6d91703605c0da1000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨200,208,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12364 :=
  Segment.checked (readColumns 128 0x1a8c616bb045b2bd16d2e85b4b716dad45b6b216dac05b6ae16dab05b6aa16d2a05b4a616ca905b0a316ba845aca016a27c5a69e16827459c9d165a705909c16226c57e9b15ca6c5649c155a745cee017cb81c0d7282381c0d4286b81c0d028ab81c0ce28e381c0cb291381c0c8294381c0c5297381c0c329a381c0c029cb81c0bd29f381c0ba2a1381c0b82a3b81c0b62a5b81c0b42a7b81c0b22a9b81c0b02ab381c0af2ad381c0ae2aeb81c0ad2b0381c0ad2b1b81c0ac2b3381c0ac2b4b81c0ad2b5b81c0ad2b7381c0ae2b8381c0af2b9381c0b12ba381c0b32bab81c0b52bbb81c0b72bc381c0b92bcb81c0bb2bd381c0be2bdb81c0c02be381c0c22beb81c0c52beb81c0c82bf381c0ca2bf381c0cd2bf381c0d02bf381c0d22beb81c0d52beb81c0d82beb81c0db2be381c0de2bdb886f4e71bcbb46f0f31bb3e86eb021b9c29cee070340ee31176381c0c83b745ddee07030ced91c79381c0be3b4c85eae0702ececd267c381c0b83b14adf6e0702d4ebd317eb81c0b33ad4de00e0702c4ea73f81381c0af382b81c0ad283b81c0ac284b81c0ab285b81c0aa286b81c0a9287b81c0a9288b81c0a8289b81c0a728ab81c0a628b381c0a628c381c0a528d381c0a528db81c0a528e381c0a528e381c0a528eb81c0a628eb81c0a728e381c0a828e381c0a928db81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14050 :=
  Segment.checked (readColumns 128 0x22ae070294a28e07029d0473389b81c0a8449ace24e0702a91c66388b81c0ac49988e20e0702b92c5e387b81c0b14d168e1ce0702cd3a57386b81c0b650150e18e0702e54651385b81c0bc52938e12e070301504c383b81c0c355124e0ae0703195a47381b81c0ca57914e00e070339644337e381c0d15b104df0e0703557440379381c0d95f0f8dd4e070375883d3660ec5aa3a16e8e45c4e0700e49cae0700e09d2e0700e09d8e0700dc9dee0700dc9e4e0700dc9eae0700dc9f0e0700dc9f6e0700e09fae0700e0a00e0700e4a04e0700e4a0ae0700e8a0ee0700f0a12e0700f4a16e0700f8a1ae070100a1ee070104a22e07010ca26e070114a2ae07011ca2ce070124a30e07012ca32e070138a32e070144a32e070150a32e070158a30e070168a2ee070174a2ee070180a2ae070190a28e0701a0a26e0701aca22e0701c0a1ce0701d0a18e0701e0a12e0701f4a0ce070208a06e07021ca02e0702349fce07024c9f8e0702649f2e07027c9ece0702989e8e0702b89e2e0702d89dae070300a6b1f74381c0cc39c4546730e19cc246730319cbf8672fa19c3dc670f419bbc466cef19abb4668eb199ba4664e8198b98660e5197b9065ce2196384656e0194b80650e0193381c0de292381c0de291b81c0de290b81c0dd28fb81c0dd28eb81c0dd28db81c0dd28c381c0dd28b381c0dd28a381c0de288b81c0de287b81c0de286381c0de28538060ee0182b80604e01803805fae017d3845f0e117ab885e4e317838c5dae410000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨200,208,288,304,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12968 :=
  Segment.checked (readColumns 128 0x1a4cc16cb105b8bf16f2ec5c0b71702d05c0b2171381c0af271381c0ac271b81c0aa271b81c0a8271b81c0a5271381c0a3271381c0a1271381c09f2702745c09c1702685bc9916ea5c5b69616ca545ac94169a4c5a09216624458c911602405768f173381649027bb81c0d954a4ce04e070354a14e070348a24e07033ca32e070330a3ee070324a4ae070314a54e070308a60e0702f8a6ae0702e8a74e0702d4a7ce0702c4a86e0702b0a8ee07029ca96e07028ca9ee070288aa4e070284aace070280ab2e070280ab8e070280abee070284ac4e070284ac8e070288acee07028cad2e070290ad6e070298adae0702a0adee0702acae2e0702b4ae4e0702bcae8e0702c8aeae0702d0aece0702dcaeee0702e4af0e0702f0af2e0702fcaf2e070308af4e070314af4e07031caf4e070328af4e070334af4e070340af4e070350af2e07035caf2e070368af0e070374aeee11bb3986eaed1ba3d46e6fd1b8c15cce070340edf0b75381c0c93b6c41dae07030ced71578381c0be3b4465e6e0702e8ecd1e7b381c0b73b1c89f2e0702d0ec1267db81c0b13ae4a9fce0702bceb12f80381c0ad3a9cd204e0702b0e973d82381c0ab383381c0aa283b81c0a9284b81c0a8285b81c0a8286381c0a7286b81c0a7287b81c0a7288381c0a7288b81c0a7289381c0a7289b81c0a828a381c0a828ab81c0a828ab81c0a928ab81c0aa28ab81c0ac28ab81c0ad28a381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14615 :=
  Segment.checked (readColumns 128 0x88381c0ad287b81c0af286b81c0b1286381c0b2429e4e16e0702d11a71385381c0b6491b0e12e0702e12e68384381c0ba4d990e10e0702f13c60383b81c0bf51174e0ce0703054a5a382381c0c45415ce06e07031d5655380b81c0ca57148dfee070335625037eb81c0d05a138df4e07034d6e4c37b381c0d65d928de2e0703698049374b81c0de6291cd9a4616b1105bc43171381c043272b81c042274b81c041276381c041277b81c041279381c04027ab81c04027bb81c04027d381c04127eb81c041280381c041281381c042282b81c043283b81c044285381c045286381c046287381c047288381c049289381c04a28a381c04c28b381c04e28c381c05028d381c05228e381c05528e381c05728eb81c05a28eb81c05d28eb81c06028eb81c06328e381c06628db81c06a28d381c06d28c381c07128b381c07528a381c079288b81c07d287381c081285b81c086283b81c08b281b81c09027fb81c09627e381c09c29bcbdf2e070288e79287ab81c0a839fc8de4e0702c0e831d77b81c0b83a1c5dd6e070304e891073381c0cd3a2c2068b011a2bec688f51a23c0688ec1a1ba0684e51a1388682e01a0381c0de29fb81c0dc29f381c0db29eb81c0d929e381c0d829db81c0d629cb81c0d529c381c0d429bb81c0d329ab81c0d229a381c0d1299381c0d0298381c0d0297381c0cf296b81c0cf295b81c0ce294b81c0ce293381c0ce292381c0ce291381c0cf28fb81c0cf28eb81c0d028d381c0d028c381c0d128ab81c0d2289381c0d2288381c0d3286b81c0d4285381c0d5283b81c0d6282b81c0d7281381c0d927fb81c0da27e381c0db27cb81c0dc27b381c0dd279b81c0de2783805dae0174b805c8e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨200,208,304,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 12699 :=
  Segment.checked (readColumns 128 0x68af85a8b916b2d45aeb116c2b85b2ac16caa45b2a616ca905b2a216c2805ae9f16aa745a89c168a6c59e9916626058e9716125857a9515c2545cce057a589eee070365409e380b81c0d5285381c0d2288b81c0cf28c381c0cc28f381c0ca292381c0c6295381c0c3297b81c0c029a381c0bc29cb81c0b829f381c0b42a1381c0af2a3b81c0ab2a5b81c0a72a7b81c0a32a9381c0a02ab381c09e2acb81c09d2ae381c09d2afb81c09d2b1381c09e2b2b81c09f2b3b81c0a02b5381c0a12b6381c0a32b7381c0a52b8381c0a82b9381c0aa2b9b81c0ac2bab81c0af2bb381c0b12bbb81c0b42bc381c0b72bcb81c0ba2bd381c0bc2bdb81c0bf2bdb81c0c22be381c0c52be381c0c82be381c0cb2be381c0ce2be381c0d22be381c0d52bdb81c0d82bdb81c0dc2bd3806f2e51bc3b06eef41bb3f06e90473381c0d03b9c29d4e070320ee30f76b81c0c23b7c4de2e0702f4edb177a381c0b83b5469eee0702d0ed11e7d381c0b13b2c89fae0702b8ec5257fb81c0ac3af4a604e0702a8eb72d82381c0a83ab4c60ce070298ea33784381c0a4385381c0a3286381c0a2286b81c0a2287381c0a1287b81c0a1288381c0a0288b81c0a0289381c0a1289b81c0a1289b81c0a228a381c0a328a381c0a428a381c0a6289b81c0a8289b81c0a9289b81c0ab289381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14602 :=
  Segment.checked (readColumns 128 0x89381c0af288381c0b0287381c0b2286381c0b4285381c0b6284381c0b8421e4e0ee0702e91a71383381c0bd491ace08e0702fd2e67381b81c0c14d98ce04e0703113e60380b81c0c651974e00e0703254c5a37f381c0cb5515cdf8e0703395a5537d381c0d158948df0e0703516a5037a381c0d75c938de0e0703697c4c374b81c0dd6212cd984916a1205b8471701185c8e0701149cee0701109d4e0701109d8e07010c9dee07010c9e4e07010c9e8e07010c9eee07010c9f4e07010c9f8e07010c9fee070110a02e070114a06e070118a0ce07011ca10e070120a14e070124a18e070128a1ce070130a20e070134a24e07013ca28e070144a2ce07014ca2ee070158a30e070160a30e07016ca30e070178a30e070184a30e070190a30e07019ca2ee0701a8a2ce0701b8a28e0701c4a26e0701d4a20e0701e4a1ce0701f4a18e070208a12e070218a0ce07022ca06e070240a00e0702589fae07026ca792a7cb81c0a139fc99ece0702a0e832179381c0af3a1c71dee0702dce8b1675b81c0c13a343dcce070334e8f071a3c0068efa1a3bcc68eee1a33a868ce61a2b8c68ae01a2381c0de2a1b81c0dc2a1381c0da2a1381c0d82a0b81c0d62a0381c0d429f381c0d329eb81c0d129e381c0d029db81c0cf29cb81c0cd29c381c0cc29b381c0cb29ab81c0ca299b81c0ca298b81c0c9298381c0c8297381c0c8295b81c0c8294b81c0c8293b81c0c8292381c0c8291381c0c928fb81c0c928eb81c0c928d381c0ca28c381c0cb28ab81c0cc289381c0cd287b81c0ce286381c0cf285381c0d0283b81c0d2282381c0d3280b81c0d527eb81c0d627d381c0d827bb81c0da27a381c0dc278381c0dd2763805cee01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨200,208,288,304,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 12671 :=
  Segment.checked (readColumns 128 0x1a8c316bafc5b2bb16d2dc5b6b416e2c45baaf16eab05baaa16eaa05baa616ea8c5b8a216e2805b69e16ca745b09c16b2685a89916926059e97165a5c58e96160a545769515b2505cce056a589f0e070360a04e070354a16e070348a26e07033ca34e070330a40e070324a4ce070318a58e07030ca62e0702fca6ce0702f0a76e0702e0a80e0702d0a88e0702c0a90e0702b0a98e0702a0aa0e070298aa8e070294aaee070290ab4e070290abae07028cac0e07028cac6e070290acce070290ad0e070294ad6e070298adae0702a0adee0702a8ae2e0702b0ae6e0702b8ae8e0702c4aece0702ccaeee0702d8af0e0702e0af2e0702ecaf4e0702f4af6e070300af6e07030caf8e070318af8e070320af8e07032caf8e070338af8e070344af8e070350af6e070360af6e07036caf4e070378af2e21bc3a06eeef1bb3d86eafe1b9c19cce070340ee30c75381c0c83b7c49dce070308edb1778b81c0be3b546de8e0702e8ed11f7bb81c0b63b2c91f2e0702ccec3287e381c0b13af4b1fce0702bceb33180b81c0ad3aa4de06e0702ace974082b81c0aa383b81c0a9284b81c0a8285381c0a7286381c0a7287381c0a6287b81c0a6288381c0a6289381c0a5289b81c0a528a381c0a528ab81c0a628b381c0a628bb81c0a628bb81c0a728bb81c0a928bb81c0aa28b381c0ab28b381c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 14465 :=
  Segment.checked (readColumns 128 0x89381c0ac288381c0ad287b81c0af287381c0b1419d8e18e0702cd166f385b81c0b5481a4e14e0702dd2a65384b81c0b94c984e10e0702f1385e383b81c0be5016ce0ce0703054658382b81c0c353154e06e0703195252381381c0c956140e00e0703315e4e37eb81c0cf59930df4e07034d6c4a37b381c0d65d120de2e0703657e46374b81c0dd62914d9a4316a9085ba41171381c040272b81c03f274381c03f275b81c03e277381c03e278b81c03e27a381c03e27bb81c03e27cb81c03e27e381c03f27fb81c03f280b81c040282381c041283381c041284381c043285381c044286b81c045287b81c047288b81c048289b81c04a28a381c04c28b381c04e28c381c05028cb81c05328d381c05528d381c05828d381c05b28d381c05e28cb81c06128cb81c06428c381c06828b381c06b28ab81c06f289b81c073288b81c077287381c07b286381c080284b81c085283381c08a281381c08f27fb81c09527e381c09a27cb81c0a127b381c0a829d4a5e6e0702bce7b2277b81c0b739fc6dd8e070304e831373b81c0cd3a142c687041a13f8684f81a13cc684ef1a0bb0682e81a039867ee319f38467ae019e381c0dd29db81c0dc29d381c0db29cb81c0d929c381c0d829bb81c0d729ab81c0d629a381c0d5299381c0d4298b81c0d3297b81c0d2296b81c0d2296381c0d1295381c0d1294381c0d1293381c0d1291b81c0d1290b81c0d128fb81c0d128e381c0d228d381c0d228bb81c0d328ab81c0d3289381c0d4287b81c0d5286b81c0d6285381c0d6283b81c0d7282b81c0d8281381c0d927fb81c0da27e381c0db27cb81c0dc27b381c0dd279b81c0de2783805dae0174b805c8e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨200,208,304,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 12400 :=
  Segment.checked (readColumns 128 0x196bc1672dc5a0b3168ac05a4ad1692a85a4a8168a985a0a4167a8c59aa1165a805929f162a785829d15e27056c9c158a6c5cce017bb81c0d8281381c0d5285b81c0d2289381c0cf28cb81c0cc28fb81c0ca292b81c0c7295b81c0c4298381c0c129b381c0be29d381c0ba29fb81c0b72a2381c0b32a4381c0af2a6381c0ab2a8381c0a72aa381c0a42abb81c0a12adb81c0a02af381c0a02b0b81c0a02b2381c0a12b3381c0a12b4b81c0a22b6381c0a32b7381c0a52b8381c0a72b9381c0a92ba381c0ab2bab81c0ae2bbb81c0b02bc381c0b32bcb81c0b52bd381c0b82bdb81c0bb2be381c0be2beb81c0c02beb81c0c32bf381c0c62bf381c0c92bf381c0cc2bf381c0cf2bf381c0d32bf381c0d62beb81c0d92beb81c0dd2be3806f6e61bd3b46f2f51bc3f46ed0573381c0d03bac2dd4e07031cee71077381c0c13b8c51e2e0702f0edd197a381c0b83b6471eee0702d0ed3207d381c0b13b3c91fae0702b8ec72880381c0ab3b04ae04e0702a4eb93082b81c0a73abcd20ee070294ea33b84b81c0a4385b81c0a3286b81c0a2287381c0a1287b81c0a0288b81c0a0289381c09f289b81c09f28a381c09f28ab81c0a028ab81c0a128ab81c0a228b381c0a328ab81c0a428ab81c0a628ab81c0a828a381c0a928a381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 14478 :=
  Segment.checked (readColumns 128 0x89b81c0ad288b81c0af287b81c0b0286b81c0b2285b81c0b5285381c0b7421d4e10e0702e5166e383b81c0bb489a4e0ae0702f92a64382381c0c04c984e06e07030d3a5d381381c0c550968e00e0703214a5737fb81c0cb54154dfae070335585237db81c0d058140df0e07034d684e37ab81c0d65c130de0e0703657a4a374b81c0dd62120d98471699145b64417010c5c6e0701089cce0701089d2e0701049d8e0701049dce0701049e2e0701009e8e0701009ece0701009f2e0701049f6e0701049fce070108a00e070108a04e07010ca08e070110a0ce070114a10e07011ca14e070120a18e070128a1ce07012ca20e070134a24e07013ca26e070144a2ae070150a2ae070158a2ae070164a2ce070170a2ae07017ca2ae070188a2ae070194a28e0701a4a26e0701b0a24e0701c0a20e0701d0a1ce0701e0a18e0701f0a14e070200a0ee070214a0ae070228a04e07023c9fee0702509f8e0702689f2e070280a732d7b381c0a739ec99e6e0702bce811f77b81c0b73a1465d8e070300e871273b81c0cd3a242868b031a2bf468af71a2bc4688ed1a23a4688e61a1b8c684e11a1381c0de2a0b81c0dd2a0381c0db29fb81c0d929f381c0d729eb81c0d629e381c0d429db81c0d329d381c0d129c381c0d029bb81c0cf29ab81c0ce29a381c0cd299381c0cc298381c0cc297b81c0cb296b81c0cb295b81c0ca294381c0ca293381c0ca292381c0ca290b81c0cb28fb81c0cb28e381c0cb28d381c0cc28bb81c0cd28ab81c0cd289381c0ce287b81c0cf286381c0d0285381c0d1283b81c0d3282381c0d4280b81c0d527f381c0d727d381c0d927bb81c0da27a381c0dc278381c0dd2763805cee01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨200,208,288,304,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 12350 :=
  Segment.checked (readColumns 128 0x673085a2bd169ae45aab616aacc5acb016b2b45aeab16b2a45aca716b2945aaa316a2885a4a016827c59c9e1662745929d162a705809b15da6c56a9b157a6c5cce017c381c0d8281b81c0d4286381c0d1289b81c0ce28d381c0cc290b81c0c9293b81c0c6296b81c0c3299381c0c029bb81c0bd29e381c0ba2a0b81c0b62a3381c0b32a5381c0af2a7381c0ac2a9381c0aa2aab81c0a92acb81c0a82ae381c0a72afb81c0a62b1381c0a62b2b81c0a62b4381c0a72b5381c0a72b6b81c0a82b7b81c0aa2b8b81c0ac2b9b81c0ae2bab81c0b02bb381c0b22bc381c0b52bcb81c0b72bd381c0b92bdb81c0bc2be381c0be2be381c0c12beb81c0c42beb81c0c72bf381c0c92bf381c0cc2bf381c0cf2bf381c0d22bf381c0d52beb81c0d92beb81c0dc2be3806f6e31bd3a46f2f01bc3dc6ecff1bac1dcee070340ee70e75b81c0c83b8c4ddce070308edd1878b81c0bd3b6475eae0702e4ed3217bb81c0b63b3499f4e0702ccec72a7eb81c0b03afcbdfee0702b8eb73481381c0ac3aacea08e0702a8e974483381c0a9384381c0a8285381c0a7286381c0a6287381c0a5287b81c0a5288b81c0a5289381c0a4289b81c0a428ab81c0a428b381c0a428bb81c0a428c381c0a428cb81c0a528cb81c0a628cb81c0a728c381c0a828c381c0a928bb81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 14327 :=
  Segment.checked (readColumns 128 0x8a381c0aa289381c0ac288381c0ae287b81c0b0411d0e1ce0702c9126c386381c0b44799ce16e0702d92663385381c0b84b97ce12e0702ed345b384381c0bd4f160e0ee0703014255382b81c0c35214ce08e0703194e50381381c0c955938e00e0703315c4b37eb81c0cf58924df4e0703496a4737b381c0d65c914de2e0703657c44374b81c0dd62108d984116a1005b83f1700f85c8e0700f49cee0700f09d4e0700f09dae0700f09e0e0700f09e6e0700f09ece0700f09f2e0700f09f6e0700f09fce0700f4a00e0700f4a04e0700f8a0ae0700fca0ee070100a12e070108a16e07010ca1ae070114a1ee070118a22e070120a26e070128a28e070130a2ce070138a2ee070144a2ee07014ca2ee070158a2ee070164a2ee070170a2ee07017ca2ce07018ca2ae070198a28e0701a8a24e0701b8a22e0701c8a1ee0701d8a18e0701e8a14e0701fca10e07020ca0ae070220a04e0702389fee07024c9f8e0702649f2e0702809ece07029c9e6e0702b8a712878381c0b639e47dd8e070300e7d1773b81c0cc3a0438681081a0408680fc1a03dc67ef319fbbc67cec19f3a467ae719e394678e219db84674e019cb81c0dd29c381c0dc29b381c0db29ab81c0da29a381c0d9299381c0d8298b81c0d7297b81c0d6297381c0d5296381c0d5295b81c0d4294b81c0d4293b81c0d3292b81c0d3291b81c0d3290381c0d328f381c0d428e381c0d428cb81c0d428bb81c0d528a381c0d5289381c0d6287b81c0d6286b81c0d7285381c0d7283b81c0d8282b81c0d9281381c0da27fb81c0db27e381c0dc27cb81c0dd27bb81c0dd27a381c0de2783805dae0174b805c8e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨200,208,304,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 12110 :=
  Segment.checked (readColumns 128 0x18cb81642cc592b01642b8590ac163aa858aa9161aa0580a715e29856ea615829c401cce017c381c0d8281b81c0d4285b81c0d1289b81c0cf28d381c0cc290381c0ca293381c0c7296381c0c4299381c0c229bb81c0bf29e381c0bc2a0b81c0b82a2b81c0b52a4b81c0b22a7381c0ae2a9381c0ab2aab81c0a82acb81c0a52ae381c0a32b0381c0a32b1b81c0a32b2b81c0a32b4381c0a32b5b81c0a42b6b81c0a52b8381c0a72b9381c0a92ba381c0ab2bab81c0ad2bbb81c0af2bcb81c0b22bd381c0b42bdb81c0b72be381c0b92beb81c0bc2bf381c0bf2bfb81c0c12bfb81c0c42c0381c0c72c0381c0ca2c0381c0cd2c0381c0d02c0381c0d42bfb81c0d72bfb81c0da2bfb81c0de2bf3846fae71be3b86f6f61bd3f86f10673381c0cf3bb431d6e07031cee91177381c0c13b9459e4e0702f0ee11a7ab81c0b73b7479f0e0702cced7227db81c0b03b4499fce0702b4ecb2a80b81c0ab3b0cba06e0702a0ebb3283381c0a63accde10e070294ea53e85381c0a3386381c0a2287381c0a1287b81c0a0288b81c09f289381c09f289b81c09e28a381c09e28ab81c09e28b381c09e28bb81c09f28bb81c0a028bb81c0a128bb81c0a328bb81c0a428b381c0a628b381c0a828b381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 14361 :=
  Segment.checked (readColumns 128 0x22ae0702b0a26e0702b4a22e0702bca1ee0702c4a1ae0702cca16e0702d50672384b81c0b8451ace10e0702e91e66383381c0bd4a188e0ae0702fd305e382381c0c24e16ce04e0703114058380b81c0c751954dfee0703294e5237eb81c0cd55940df6e0703415e4d37c381c0d35992cdeae0703596e49378381c0d95e11cdd2e07037586463659105a44316d1085c041171b81c040273381c03f274381c03f275b81c03e277381c03e278381c03e279b81c03e27ab81c03e27c381c03e27d381c03f27eb81c03f27fb81c040280b81c041281b81c042282b81c043283b81c044284b81c046285b81c048286b81c049287381c04b288381c04d288b81c04f289381c052289b81c054289b81c057289b81c05a289b81c05d289b81c060289381c063289381c067288b81c06a287b81c06e287381c072286381c076285b81c07b284b81c07f283381c084282381c089281381c08e27fb81c09327e381c09927d381c09f27bb81c0a629acb9e6e0702b8e772478381c0b639f475d8e070300e811573b81c0cc3a1434685061a1400686fa1a13d4684f11a13b4684ea1a0b9c682e41a038867ee019f381c0dd29f381c0dc29eb81c0da29e381c0d929db81c0d729d381c0d629c381c0d429bb81c0d329b381c0d229a381c0d1299b81c0d0298b81c0cf298381c0ce297381c0ce296381c0cd295381c0cd294381c0cd293381c0cd291b81c0cd290b81c0cd28fb81c0cd28e381c0cd28d381c0ce28bb81c0ce28a381c0cf289381c0d0287b81c0d0286381c0d1285381c0d2283b81c0d4282381c0d5280b81c0d627f381c0d827db81c0d927bb81c0db27a381c0dc278381c0de2763805cee01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨200,208,288,304,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 12007 :=
  Segment.checked (readColumns 128 0x18ec0165ae8598b6166acc59cb01672b859cab166aa4598a8165a9c592a6163a94588a4160a9057aa415ba9055ea610073b805f2e07035ca06e070350a18e070344a28e070338a36e07032ca44e070324a50e070318a5ce070310a66e070304a72e0702f8a7ce0702eca84e0702e0a8ee0702d4a96e0702c8a9ee0702bcaa6e0702b4aaee0702b0ab4e0702acabce0702a8ac2e0702a4ac8e0702a4acee0702a4ad2e0702a4ad8e0702a4adce0702a8ae2e0702b0ae6e0702b8aeae0702c0aece0702c8af0e0702d0af2e0702d8af6e0702e0af8e0702ecafae0702f4afce070300afce070308afee070314afee070320b00e070328b00e070334b00e070340b00e07034cb00e070358afee070364afee070374afce01beb946f8ea1bdbc46f4f81bc4006ef0873b81c0cf3bac3dd6e07031cee71577b81c0c13b8469e4e0702f4edd1e7ab81c0b93b5c8df0e0702d4ed1277db81c0b23b2cb1fce0702c0ec33180381c0ad3ae4da06e0702aceaf3c82b81c0aa383b81c0a8284b81c0a7285b81c0a6286b81c0a5287b81c0a4288b81c0a4289381c0a328a381c0a328ab81c0a228bb81c0a228c381c0a228cb81c0a228d381c0a328d381c0a328d381c0a428d381c0a528d381c0a728cb81c0a828cb81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 14220 :=
  Segment.checked (readColumns 128 0x22ae0702a4a26e0702a8a24e0702b0a20e0702b90271387b81c0b0441a8e1ce0702cd1a64386381c0b548980e16e0702dd2a5c385381c0ba4c964e12e0702f53856383b81c0bf4f94ce0ce0703094650382381c0c553138e04e070321524b380381c0cb56924dfce07033d604737db81c0d25a114deee0703557043378b81c0d95e904dd4e07037586403658f85a63d16d8f05c03b172381c03b273b81c03a275381c03a276b81c039278381c039279381c03927ab81c03927c381c03a27d381c03a27eb81c03a27fb81c03b280b81c03c282381c03d283381c03e284381c03f285381c041286381c042286b81c044287b81c046288b81c048289381c04a28a381c04c28ab81c04f28ab81c05128ab81c05428ab81c05728ab81c05a28a381c05d28a381c061289b81c064289381c068288381c06c287b81c070286b81c074285b81c079284b81c07d283b81c082282381c087281381c08c27fb81c09227e381c09827cb81c09f27bb81c0a627a381c0ad278b81c0b629b495dae0702fce751b74381c0cc39e44867b0c19ec1867b0019ebec67af719ebcc678f019e3b4676eb19d3a0672e619cb90670e219bb8466ce019ab81c0de299b81c0dd299381c0dc298b81c0db298381c0da297381c0d9296b81c0d8295b81c0d7294b81c0d7294381c0d6293381c0d6292381c0d6291381c0d628fb81c0d628eb81c0d628db81c0d628cb81c0d628b381c0d628a381c0d7288b81c0d7287b81c0d7286381c0d8285381c0d9283b81c0d9282b81c0da281381c0db27fb81c0db27e381c0dc27d381c0dd27bb81c0de27a381c0de278b805dce0174b805c8e01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨200,208,304,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 11909 :=
  Segment.checked (readColumns 128 0x73381c0de27c381c0d7281b81c0d4286381c0d128a381c0ce28db81c0cc290b81c0ca293b81c0c7296b81c0c5299b81c0c229c381c0c029eb81c0bd2a1381c0ba2a3381c0b72a5b81c0b42a7b81c0b12a9b81c0ae2abb81c0ab2adb81c0a82af381c0a72b0b81c0a62b2381c0a62b3b81c0a52b5381c0a62b6b81c0a62b7b81c0a72b8b81c0a92b9b81c0aa2bab81c0ac2bbb81c0ae2bcb81c0b12bd381c0b32be381c0b52beb81c0b82bf381c0ba2bfb81c0bd2c0381c0c02c0b81c0c22c0b81c0c52c0b81c0c82c1381c0cb2c1381c0ce2c1381c0d12c1381c0d42c0b81c0d82c0b81c0db2c0381c0de2c038c6fee81bf3bc6faf71bdbfc6f50773b81c0cf3bc435d6e07031ceed1377b81c0c03ba461e4e0702ecee51c7b381c0b73b7c81f2e0702ccedb247e381c0b03b54a1fee0702b4ecf2c80b81c0aa3b1cc208e0702a0ebf3583381c0a63ad4ea12e070290ea74185b81c0a2386b81c0a1287b81c0a0288381c09f289381c09e289b81c09e28ab81c09d28b381c09d28bb81c09d28c381c09d28c381c09e28cb81c09f28cb81c0a028cb81c0a128cb81c0a328c381c0a428c381c0a628bb81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 14259 :=
  Segment.checked (readColumns 128 0x8b381c0aa28a381c0ac289381c0ad288381c0b0287381c0b2286381c0b4411bce16e0702d91268384b81c0b94718ce0ee0702ed245f383381c0be4b16ce08e0703053458381b81c0c34f154e02e0703194452380381c0c95313cdfce070331544d37db81c0cf5712cdf2e070349644937ab81c0d55b11cde0e0703657845374b81c0dd6110cd94421691005b23f16f8f85c4e0700f89cae0700f49d0e0700f09d6e0700f09dae0700f09e0e0700f09e4e0700f09eae0700f09eee0700f09f2e0700f09f8e0700f49fce0700f8a00e0700fca04e070100a08e070104a0ce070108a10e070110a12e070114a16e07011ca1ae070124a1ce07012ca1ee070134a20e070140a22e070148a22e070154a22e070160a22e07016ca22e070178a20e070188a20e070194a1ee0701a4a1ce0701b4a1ae0701c4a16e0701d4a12e0701e4a10e0701f8a0ce070208a08e07021ca02e0702349fee0702489fae0702609f4e0702789eee0702949e8e0702b4a632f78b81c0b539d489dae0702fce7b1974381c0cc39fc406810a1a0410680fe1a03e4680f41a03c4680ed19fba867ee819f39467ae319eb84678e019db81c0dd29d381c0db29cb81c0da29c381c0d929bb81c0d729b381c0d629a381c0d5299b81c0d4299381c0d3298381c0d2297b81c0d1296b81c0d0295b81c0d0294b81c0cf293b81c0cf292b81c0cf291b81c0cf290381c0cf28f381c0cf28e381c0cf28cb81c0d028bb81c0d028a381c0d0289381c0d1287b81c0d2286381c0d3285381c0d3283b81c0d4282381c0d6280b81c0d727f381c0d827db81c0d927c381c0db27a381c0dc278b81c0de2763805cee01000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨200,208,256,320,81920,98304⟩ := (cutB 288 (cutF 90112 (cutB 272 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutF 94208 (cutB 272 b4_ok b5_ok) (cutB 272 b6_ok b7_ok))) (cutF 90112 (cutF 86016 (cutB 304 b8_ok b9_ok) (cutB 304 b10_ok b11_ok)) (cutF 94208 (cutB 304 b12_ok b13_ok) (cutB 304 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
