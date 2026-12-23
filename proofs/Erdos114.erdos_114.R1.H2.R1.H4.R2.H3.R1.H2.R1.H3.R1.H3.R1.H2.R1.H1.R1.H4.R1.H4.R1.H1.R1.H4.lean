import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨240,248,160,176,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14471 :=
  Segment.checked (readColumns 128 0x87b81c0d6288381c0d1288381c0cc288b81c0c8288b81c0c4288b81c0c0289381c0bd289381c0b9289381c0b6289381c0b3289381c0b0289b81c0ad289b81c0aa289b81c0a7289b81c0a4289381c0a2289381c09f289381c09d288b81c09a288b81c098288381c096287b81c094287b81c092287381c090286b81c08e285b81c08c285381c08b284381c089283b81c088282b81c086281b81c085280b81c08427fb81c08327eb81c08227db81c08127cb81c08127bb81c08027a381c07f279381c07f277b81c07f276381c07e274b81c07e273381c07f271b81c07f26f9fc5b68016aa0059c8116320857e831733816c8427b381c0d956a1ce00e070359488c384381c0d3287b81c0d028ab81c0cd28db81c0cb290b81c0c9293381c0c7295b81c0c5297b81c0c3299b81c0c129c381c0c029db81c0bf29fb81c0be2a1b81c0be2a3381c0bd2a4b81c0bd2a6381c0bd2a7b81c0bd2a9381c0be2aa381c0be2abb81c0bf2acb81c0c02adb81c0c12aeb81c0c22afb81c0c32b0381c0c52b1381c0c72b1b81c0c82b2381c0ca2b2381c0cc2b2b81c0ce2b3381c0d02b3381c0d12b3381c0d32b3381c0d52b3381c0d72b2b81c0d82b2b81c0da2b2381c0dc2b1b81c0de2b13806c2e31afba06bcec1ae3c5368e2acbdd40882abbf148842aa4094c812a8c214e7e2a6c414e7c2a4469d2e07035d467c4a0495dae0703513e7b478381c0d14d9ecde6e0703412e7b37b381c0ce4a1ecdf2e070331207b37db81c0cb469f0dfce070325127e380b81c0c8281b81c0c6283381c0c4284b81c0c1285b81c0bf287381c0bc288b81c0b928a381c0b528c381c0b128db81c0ac28fb81c0a6291b81c09d294381c0b55aa24e5ce0702c9648439a381c08229db81c0812a1381c0812a3b81c0832) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13404 :=
  Segment.checked (readColumns 128 0x276e0701d4a72e0701c4a6ee0701b4a6ae0701a8a66e07019ca62e070190a5ee070184a5ae070178a56e0702793c5b394b81c09c4e160e4ee07026d3655392381c09a4d14ce42e070265325138fb81c0974b938e38e0702592c4c38c381c0954a928e2ae0702512848388b81c0ba5d2512847486b81c0ba5d24d2645484381c0cd66ae5729249111604e070331804237e381c0d360104deae0703658440375b81c0de638fcd9e3e16d0f85c4e0700f49cee0700f49d6e0700f49dee0700f49e6e0700f49eee0700f49f6e0700f49fee0700f8a04e0700f8a0ae0700fca12e070100a18e070104a1ee070108a24e07010ca28e070110a2ce070118a30e07011ca32e070124a36e07012ca38e070134a3ae07013ca3ce070148a3ee070150a3ee070158a3ee070164a3ce070170a3ae07017ca36e070188a32e070198a2ce0701a4a26e0701b4a20e0701c4a1ae0701d0a14e0701e0a0ee0701f4a08e070204a02e0702189fee0702289f8e07023c9f4e0702509f0e0702649eae07027c9e6e0702909e2e0702a89e0e0702c09dce0702dc9d8e0702f89d2e0703189cce070340800000000000000000000000000000000000001b4cd171381c0c8273381c0c5274b81c0c4276381c0c4277b81c0c4279381c0c527ab81c0c727cb81c0c927eb81c0cb281381c0ce283b81c0d22853d5eae07035ce1ae5187b81c0dd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨240,248,176,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14067 :=
  Segment.checked (readColumns 128 0x210e07035ca12e070348a12e070338a12e070328a14e070318a14e070308a16e0702fca16e0702f0a18e0702e4a18e0702d4a1ae0702c8a1ae0702bca1ae0702b4a1ae0702a8a1ce07029ca1ce070290a1ce070288a1ae07027ca1ae070274a1ae07026ca18e070260a18e070258a16e070250a16e070248a14e070240a12e070238a0ee070234a0ce07022ca08e070228a06e070220a02e07021ca00e0702189fce0702149f8e0702109f4e07020c9f0e0702089ece0702049e6e0702009e2e0702009dce0701fc9d8e0701fc9d2e0701f89cce0701f89c6e0701f89c07e16e1fc5ac7f1679fc58e801602005cce05ba089ece0703655c84380381c0d653a1ce10e07034d3c8c388381c0d028b381c0cd28e381c0ca290b81c0c7293b81c0c5296381c0c3298381c0c029ab81c0bf29cb81c0bd29eb81c0bb2a0b81c0ba2a2381c0b92a4381c0b92a5b81c0b82a7381c0b82a8b81c0b82aa381c0b82ab381c0b92acb81c0b92adb81c0ba2aeb81c0bb2afb81c0bc2b0b81c0be2b1b81c0bf2b2381c0c12b2b81c0c32b3381c0c52b3b81c0c72b4381c0c82b4b81c0ca2b4b81c0cc2b4b81c0ce2b4b81c0d02b4b81c0d22b4b81c0d42b4b81c0d62b4381c0d82b4381c0da2b3b81c0dc2b3381c0de2b2b846c6e51b13a86c0f01af3d46b8fb1acc046ad091a9c45cee070358e9d1975b81c0d23a4c89dce07033ce812d78b81c0cd37a381c0cc27bb81c0ca27cb81c0c927e381c0c727f381c0c6280381c0c5281b81c0c3282b81c0c2283b81c0c0285381c0be286381c0bc287b81c0b9288b81c0b628a381c0b328bb81c0b028db81c0ac28f381c0a7291b81c0a2294381c09b297b81c09429c381c08f2a0381c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13099 :=
  Segment.checked (readColumns 128 0x262e0701eca60e0701dca5ee0701cca5ce0701bca5ae0702994c6b395b81c068295381c0a251190e50e0702854261393b81c09f4f978e4ae0702793c5b391b81c09d4e964e42e07026d365638fb81c09a4d14ce38e070265325138cb81c0984c13ce2ce07025d2e4d389b81c0bb5da592c4b487b81c0bb5da552a49485b81c0ba5d2512847483b81c0c460118e04e0703357c4437e381c0d45f90cdeae0703658442375b81c0de63904d9e4016c8fc5c4e0700f89cce0700f89d4e0700f89dce0700f89e4e0700f89ece0700f89f4e0700f89fae0700f8a02e0700fca08e0700fca0ee070100a16e070104a1ce070108a22e07010ca28e070110a2ce070118a32e07011ca36e070124a3ae07012ca3ce070134a40e07013ca42e070144a44e07014ca44e070158a46e070164a44e07016ca42e070178a3ee070184a3ce070194a36e0701a0a32e0701b0a2ae0701bca24e0701cca1ee0701dca16e0701eca10e070200a0ae070210a04e0702249fee0702389f8e07024c9f2e0702609eee0702749eae07028c9e4e0702a49e0e0702bc9dce0702d89d8e0702f49d2e0703189cce070340800000000000000000000000000000000000000001c0ce172381c0cb273b81c0ca274b81c0ca276381c0ca277381c0cc278b81c0cd27b381c0d027eb81c0d32813c5e2e070360e0ce5183b81c0dd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨240,248,160,176,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14431 :=
  Segment.checked (readColumns 128 0x21ae070358a1ae070344a1ae070330a1ae070320a1ae070310a1ce070304a1ce0702f4a1ce0702e8a1ce0702dca1ce0702d0a1ee0702c4a1ee0702b8a1ee0702aca1ee0702a0a1ee070294a1ce07028ca1ce070280a1ce070278a1ae070270a1ae070264a18e07025ca16e070254a14e07024ca14e070244a12e07023ca0ee070238a0ce070230a08e07022ca04e070228a02e0702249fee07021c9fae0702189f6e0702149f2e0702149eee0702109eae07020c9e4e07020c9e0e0702089dae0702089d6e0702049d0e0702049cae0702089c4e0702089be8216d20c5ac8416821059285160a1857487173381608a27bb81c0d952a3ce02e070354a12e070348a20e070340a2ee070334a3ae07032ca44e070324a50e07031ca58e070314a62e070310a6ce07030ca74e070308a7ce070304a84e070300a8ae070300a92e0702fca98e0702fca9ee0702fcaa4e0702fcaaae070300aaee070300ab4e070304ab8e070308abce07030cac2e070310ac4e070314ac8e07031cacae070320acce070328acee070330ad0e070334ad2e07033cad2e070344ad4e070348ad4e070350ad4e070358ad4e07035cad2e070364ad2e07036cad0e070370acee070378acce01b2b906c8e94da20ac4ee5020cac0f351a00abcf8531f4ab8fd539ecab303541e4aad09541dcaa511541d8a9d1a74b81c0d6519d528f2477381c0d34f9d51e2e070341367537ab81c0ce4b9d4deee070331267537d381c0cb481d8dfae0703251877380381c0c7441e0e04e070319067b382b81c0c4283b81c0c2285381c0bf286b81c0bd288381c0ba289381c0b728ab81c0b428c381c0b028e381c0ac28fb81c0a7291b81c0a1294381c099296b81c08c299b81c08629db81c0832a1381c0822a4381c0842) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13441 :=
  Segment.checked (readColumns 128 0x9d381c07329c381c07029b381c06c29a381c068299381c065298b81c062297b81c05e296b81c09e4f16ce56e0702713858394b81c09b4d958e4ee0702693453392381c0984c140e44e07025d2e4e38fb81c0964b130e38e0702552a4a38cb81c0944a120e2ae0702e9749349919222e0702e572924911121ae0702e5729148909210e0703117e41381b81c0cd5e8fcdfae07034d7c3e37ab81c0d8608f4dd6e0703798c3c3670ec5b03b1700e85cce0700e89d4e0700e89dce0700e49e4e0700e89ece0700e89f4e0700e89fae0700e8a02e0700eca08e0700f0a0ee0700f0a14e0700f4a1ae0700f8a20e070100a24e070104a28e07010ca2ce070110a2ee070118a32e070120a34e070128a36e070130a36e07013ca38e070144a38e070150a36e070158a34e070164a30e070170a2ee070180a28e07018ca24e070198a1ee0701a8a1ae0701b8a14e0701c8a0ee0701d8a0ae0701e8a04e0701fca00e07020c9fce0702209f6e0702349f2e0702489eee07025c9ece0702749e8e07028c9e4e0702a49e0e0702bc9dee0702d89dae0702f49d4e0703149cee0703408000000000000000000000000000000000000001beca172381c0c6273b81c0c5275381c0c4276b81c0c5278381c0c6279b81c0c727b381c0c927d381c0cb27fb81c0ce282381c0d22843d1e8e07035ce14e5186381c0dd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨240,248,176,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13851 :=
  Segment.checked (readColumns 128 0x83381c0d7283381c0d2283381c0ce283381c0ca283381c0c6283b81c0c3283b81c0bf284381c0bc284381c0b9284381c0b6284b81c0b3284b81c0b0284b81c0ad284b81c0ab285381c0a8285381c0a6284b81c0a3284b81c0a1284b81c09e284b81c09c284381c09a284381c098283b81c096283381c094282b81c092282381c090281b81c08e281381c08d280381c08c27fb81c08a27eb81c08927db81c08827cb81c08727bb81c08627ab81c085279b81c084278b81c084277b81c083276b81c082275381c082274381c082272b81c081271381c08126fa045b68216ba085a28316520c5848415da145cce05921c9eee070365508a380b81c0d54e244e14e070348a22e07033ca2ee070334a3ce070328a46e070320a50e070318a5ae070310a64e070308a6ee070300a76e0702fca7ee0702f8a86e0702f4a8ee0702f0a94e0702eca9ae0702ecaa2e0702ecaa8e0702ecaaee0702ecab2e0702ecab8e0702f0abce0702f4ac0e0702f4ac6e0702f8ac8e070300acce070304acee07030cad2e070314ad4e070318ad6e070320ad8e070328ad8e070330adae070338adae07033cadae070344adae07034cadae070354adae07035cad8e070364ad8e07036cad6e070374ad4e01b4b8c6cee71b33b06c8f11b13dc6c0fc1af4086b70a1abc49d0e070354ea71a76381c0d13a7489dee070338e8f2c79381c0cc37ab81c0ca27c381c0c927db81c0c727eb81c0c6280381c0c4281381c0c3282381c0c1283b81c0bf284b81c0be286381c0bc287381c0ba288381c0b7289b81c0b528b381c0b228c381c0ae28db81c0ab28fb81c0a7291b81c0a2293b81c09d297381c09729bb81c09229fb81c0912) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13131 :=
  Segment.checked (readColumns 128 0x25ee0701eca5ce0702ad5676397381c0a9549c8e5ae07029d4e6d396381c0a5529a4e56e07028d4666395381c0a150988e50e070281405f393b81c09e4f170e4ae0702753a59391b81c09b4d958e42e070269345338fb81c0994c944e38e07025d2e4e38d381c0bb5da592c4c48bb81c0bb5da552a4a489b81c0ba5d2512848488381c0ba5d24d2646486381c0cd66ae572924911160ee0703217643381381c0ce5d904df8e0703517a4037ab81c0d9600fcdd6e0703798a3e3670f45b03c1700ec5cae0700ec9d2e0700ec9dae0700ec9e2e0700e89eae0700ec9f2e0700ec9f8e0700ec9fee0700f0a06e0700f0a0ce0700f4a12e0700f8a18e0700fca1ee070100a24e070104a28e07010ca2ee070110a32e070118a36e070120a38e070128a3ae070130a3ce070138a3ee070140a3ee07014ca3ee070158a3ce070160a3ae070170a36e07017ca32e070188a2ce070194a28e0701a4a22e0701b4a1ce0701c4a16e0701d4a10e0701e4a0ae0701f4a06e070208a00e07021c9fce0702309f6e0702449f2e0702589eee0702709eae0702849e6e07029c9e2e0702b89dee0702d49dae0702f09d4e0703149cce07033c800000000000000000000000000000000000000001b6d2171381c0cc272b81c0ca274381c0ca275381c0cb276b81c0cc277b81c0ce279381c0d027d381c0d32803c1e0e070360e06e5182b81c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨248,256,160,176,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14394 :=
  Segment.checked (readColumns 128 0x21ae07036ca1ae070350a1ce07033ca1ce07032ca1ee07031ca1ee07030ca1ee0702fca20e0702f0a20e0702e4a20e0702d4a22e0702c8a22e0702bca22e0702b0a22e0702a4a22e070298a22e070290a22e070284a22e070278a22e070270a20e070268a20e07025ca1ee070254a1ce07024ca1ce070244a1ae07023ca18e070234a14e07022ca12e070228a0ee070220a0ce07021ca08e070218a04e070210a00e07020c9fce0702089f8e0702049f4e0702009f0e0702009ece0701fc9e6e0701f89e2e0701f89dce0701f49d6e0701f49d0e0701f49cae0701f49c4e0701f89be7e16d1f85a87f1669fc58a8015f2045d4e070375688337c381c0d956218e04e070355468a385381c0d2288b81c0cf28bb81c0cd28eb81c0ca291381c0c8293b81c0c6296381c0c4298381c0c229ab81c0c029cb81c0bf29eb81c0be2a0381c0bd2a2381c0bc2a3b81c0bc2a5b81c0bb2a7381c0bb2a8381c0bc2a9b81c0bc2ab381c0bc2ac381c0bd2adb81c0be2aeb81c0bf2afb81c0c02b0381c0c22b1381c0c32b1b81c0c52b2381c0c72b2b81c0c92b3381c0cb2b3b81c0cc2b3b81c0ce2b3b81c0d02b4381c0d22b4381c0d42b3b81c0d52b3b81c0d72b3b81c0d92b3381c0db2b2b81c0dd2b2381c0de2b1b846c4e51b03a86bcef1ae3d1348d2ad3e93e872abc0144842aac1548812a8c39c4e070375487f4a645dd2e070359407e4a3c81dae07034d387e49e4b5e0e070345327d479b81c0cf4a9f4dece070335247d37c381c0cc471f8df6e070329147f37eb81c0c9280381c0c7281381c0c5282b81c0c3283b81c0c1285381c0bf286b81c0bc288381c0b9289381c0b528ab81c0b128cb81c0ad28e381c0a7290381c09e292381c0b65b22ce54e0702cd6685398381c08329c381c0822a0381c0822) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13376 :=
  Segment.checked (readColumns 128 0x9e381c07b29d381c07729bb81c07329b381c07029a381c06c299381c069298381c065297381c062296381c0a05017ce54e0702793c5c394381c09d4e964e4ce0702713857391b81c09a4d150e42e070265325238f381c0984c140e36e07025d2e4d38bb81c0964b12ce28e0702ed76954a929220e0702e974944a121218e0702e974934991920ee0703198045380b81c0ce5f10cdf6e0703517e42379b81c0da61104dd0e0641009a03f16d8f85c4e0700f89cee0700f89d6e0700f49dee0700f49e6e0700f49eee0700f89f6e0700f89fce0700f8a04e0700fca0ae070100a10e070100a18e070104a1ee070108a24e07010ca28e070114a2ce070118a30e070120a34e070128a36e070130a3ae070138a3ce070140a3ee070148a40e070154a40e07015ca40e070168a3ee070174a3ce070180a38e07018ca34e070198a2ee0701a8a28e0701b4a22e0701c4a1ce0701d4a16e0701e4a10e0701f4a0ae070208a04e0702189fee07022c9f8e0702409f4e0702549eee0702689eae07027c9e6e0702949e2e0702ac9dee0702c49dae0702e09d6e0702fc9d2e0703209cae07034c8000000000000000000000000000000000000001b8cf171b81c0ca273b81c0c8275381c0c7276b81c0c7278381c0c8279b81c0c927bb81c0cb27e381c0cd280b81c0d0282b81c0d4284bd1e8e070364e18e21) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨248,256,176,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14073 :=
  Segment.checked (readColumns 128 0x20ae07036ca0ce070354a0ce070344a0ce070334a0ee070324a0ee070314a10e070308a10e0702f8a12e0702eca14e0702e0a14e0702d4a16e0702c8a16e0702bca18e0702b0a18e0702a4a18e070298a18e070290a18e070284a18e07027ca18e070270a18e070268a16e070260a16e070254a14e07024ca12e070244a12e07023ca0ee070234a0ce070230a0ae070228a06e070224a04e07021ca00e0702189fee0702149fae0702109f6e07020c9f2e0702089eee0702049eae0702009e4e0701fc9e0e0701fc9dce0701f89d6e0701f89d0e0701f49cae0701f49c4e0701f49be7d16d9f45aa7e1671f858c7e15f1fc5d4e0703756c8137c381c0d956a0ce04e0703554c86385381c0d24f228e22e07033ca30e070330a3ae070324a46e070318a50e070310a5ae070304a62e0702fca6ce0702f4a74e0702eca7ce0702e8a84e0702e4a8ae0702e0a92e0702dca98e0702dca9ee0702d8aa4e0702d8aaae0702dcab0e0702dcab4e0702e0abae0702e0abee0702e4ac2e0702e8ac6e0702f0ac8e0702f8acae0702fcacee070304ad0e07030cad2e070314ad4e07031cad4e070324ad6e07032cad6e070334ad6e07033cad6e070344ad6e07034cad6e070354ad4e07035cad4e070364ad2e07036cad0e070374acee01b2b906c8e91b13b86c0f31af3e46b8ff1acc1dc0dd2ab43dcee070354ea51775b81c0d13a6c7ddce070338e8f2778b81c0cd379b81c0cb27b381c0c927cb81c0c827db81c0c727eb81c0c5280381c0c4281381c0c3282381c0c1283381c0bf284b81c0be285b81c0bb286b81c0b9288381c0b6289381c0b328ab81c0b028c381c0ac28db81c0a828fb81c0a2292381c09c295381c094299b81c0902) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13030 :=
  Segment.checked (readColumns 128 0x98381c085297b81c080297381c0ae571ece5ae0702ad5676396381c0a9549c8e56e07029d4e6e395381c0a5529a8e52e07028d4666393b81c0a25118ce4ce0702814060392381c09f4f974e44e0702753a5a390381c09c4e15ce3ce07026d365538db81c0994c948e30e0702f178984c14122ae0702f178974b939224e0702ed76964b13121ce0702ed76954a929214e0703359ac4622e974944a121a0ce0703257847380381c0d05e114df4e0703557c44379b81c0da6110cdd0e0639089a04116d9005c4e0700fc9cce0700fc9d6e0700fc9dee0700fc9e4e0700fc9ece0700fc9f4e0700fc9fae0700fca02e070100a08e070100a0ee070104a14e070108a1ae07010ca20e070110a26e070114a2ce070118a30e070120a36e070128a3ae07012ca3ee070134a40e07013ca42e070148a44e070150a46e070158a46e070164a44e070170a44e07017ca40e070188a3ce070194a38e0701a4a32e0701b0a2ce0701c0a26e0701d0a1ee0701e0a18e0701f0a10e070200a0ae070214a04e0702289fee07023c9f8e0702509f2e0702649eee0702789e8e0702909e4e0702a89e0e0702c09dae0702dc9d6e0702fc9d0e07031c9c8e07034c8000000000000000000000000000000000000000001c0d0172381c0ce273b81c0cd275381c0cd276b81c0ce278381c0d027ab81c0d227e381c0d5280bc1e0e070368e08e21) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨248,256,160,176,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14361 :=
  Segment.checked (readColumns 128 0x85381c0db285b81c0d4285b81c0cf285b81c0cb285b81c0c7285b81c0c3285b81c0c0286381c0bc286381c0b9286381c0b6286b81c0b3286b81c0b0286b81c0ad286b81c0aa286b81c0a7286b81c0a5286b81c0a2286b81c09f286381c09d286381c09b286381c098285b81c096285381c094284b81c092284b81c090284381c08e283381c08d282b81c08b281b81c08a281381c089280381c08827f381c08627e381c08527d381c08427c381c08427b381c08327a381c082279381c082277b81c081276b81c081275381c080273b81c080272381c0802702005bc8116d2045aa82167a0c58e8316021057286175b81c0dd57a20df2e070361488d381b81c0d4285b81c0d2289381c0cf28c381c0cc28f381c0ca292381c0c8294b81c0c6297381c0c4299381c0c329bb81c0c229db81c0c029fb81c0bf2a1b81c0bf2a3b81c0be2a5381c0be2a6b81c0be2a8381c0be2a9b81c0be2ab381c0be2acb81c0bf2adb81c0bf2af381c0c02b0381c0c12b1381c0c22b2381c0c42b2b81c0c52b3381c0c72b4381c0c92b4b81c0ca2b5381c0cc2b5381c0ce2b5b81c0cf2b5b81c0d12b5b81c0d32b5b81c0d52b5b81c0d62b5b81c0d82b5b81c0da2b5381c0db2b4b81c0dd2b43806cee21b339c6c8eb4da1cac6f05020cac2f6511fcabefb521f4ab901529ecab306531e4aad0f71381c0dd529dd2a51775381c0d5509dd29b2077381c0d24e9dd28b2b78b81c0d04c9dd1e8e0703392a7737bb81c0cc491dcdf4e0703291c7837e381c0c9451e4dfee07031d0c7b380b81c0c5282381c0c3283381c0c1284b81c0bf286381c0bd287381c0ba288b81c0b728a381c0b428bb81c0b028d381c0ac28eb81c0a7290381c0a1292381c099294b81c08c297b81c08629bb81c08329fb81c0832) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13402 :=
  Segment.checked (readColumns 128 0x9db81c07b29cb81c07729bb81c07229ab81c0a7539b8e66e0702994c6b399381c0a45219ce60e0702894463397381c0a050180e58e07027d3e5d395381c09d4e968e50e0702713857393381c09a4d150e48e0702653252390b81c0984c13ce3ce07025d2e4d38db81c0964b12ce30e0702ed76954a925228e0702e974944a11d220e0702e9749349915218e0703359ac361ae572924910da0ee0703217642381381c0cf5d900df6e0703517a3f37a381c0da608f8dd0e0703798c3d3678f05b43b1700ec5cce0700ec9d4e0700e89dce0700e89e4e0700e89ece0700ec9f2e0700ec9fae0700eca00e0700f0a08e0700f0a0ee0700f4a14e0700f8a1ae0700fca20e070100a24e070108a28e07010ca2ce070114a30e07011ca32e070124a34e07012ca36e070134a38e07013ca38e070148a3ae070150a38e07015ca36e070168a32e070174a2ee070180a2ae070190a26e07019ca20e0701aca1ae0701bca14e0701c8a10e0701dca0ae0701eca06e0701fca00e0702109fce0702249f6e0702389f2e07024c9eee0702609eae0702789e8e07028c9e4e0702a49e0e0702c09dce0702dc9d8e0702f89d4e07031c9cae07034880000000000000000000000000000000000000001c0cc172381c0c9274381c0c8275b81c0c8277381c0c8278b81c0c927a381c0cb27c381c0cd27f381c0d0281381c0d42833cde6e070364e12e21) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨248,256,176,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13881 :=
  Segment.checked (readColumns 128 0x206e07036ca06e070354a06e070344a06e070334a06e070324a08e070314a08e070308a0ae0702fca0ae0702eca0ce0702e0a0ce0702d4a0ee0702c8a0ee0702bca10e0702b4a10e0702a8a10e07029ca10e070294a10e070288a10e070280a10e070274a0ee07026ca0ee070264a0ce07025ca0ce070254a0ae07024ca08e070244a06e07023ca04e070238a00e0702309fee07022c9fce0702289f8e0702209f4e07021c9f0e0702189eee0702149eae0702109e6e07020c9e0e07020c9dce0702089d8e0702089d2e0702049cee0702049c8e0702009c4e0702009bc8016d2005ac8116820459082160a0c57483175b81c0dd58a18df2e0703614e89381b81c0d44e23ce16e070344a24e070338a32e070330a3ee070324a4ae07031ca54e070314a5ee07030ca66e070304a70e0702fca78e0702f8a80e0702f0a88e0702eca90e0702eca96e0702e8a9ee0702e4aa4e0702e4aaae0702e4ab0e0702e4ab6e0702e8abae0702e8ac0e0702ecac4e0702f0ac8e0702f4acce0702f8acee070300ad2e070308ad4e07030cad6e070314ad8e07031cadae070324adce070328adce070330adee070338adee070340adee070348adee070350adce070358adce070360adae070368adae070370ad8e070378ad6e11b4b946d0ea1b33bc6caf51b1bec6c1011af425c4e070370eb51174381c0d43abc61d8e070340ea52077b81c0cd3a6ca1e4e07032ce89337ab81c0ca37bb81c0c827d381c0c627eb81c0c527fb81c0c4281381c0c2282381c0c1283381c0bf284381c0bd285381c0bb286b81c0b9287b81c0b7288b81c0b428a381c0b228b381c0ae28cb81c0ab28e381c0a7290381c0a2292381c09d294b81c097298b81c0922) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13057 :=
  Segment.checked (readColumns 128 0x97381c088297381c081296b81c0ae571ece58e0702ad5675396381c0a9549c4e56e0702994c6c395381c0a4521a0e52e0702894464393b81c0a150984e4ce07027d3e5e392381c09e4f16ce44e0702713858390381c09b4d954e3ce070265325238db81c0bc5e261305048cb81c0bc5e25d2e4d48b381c0bb5da592c4b489381c0bb5da552a49487b81c0ba5d2512847485b81c0c45c118e0ce0703297044380b81c0d05d108df6e0703557841379b81c0da60100dd0e0703798c3f3678f85b23d1700f05cae0700f09d2e0700f09dae0700ec9e2e0700ec9eae0700f09f0e0700f09f8e0700f09fee0700f0a04e0700f4a0ce0700f8a12e0700fca18e070100a1ce070104a22e070108a28e07010ca2ce070114a32e07011ca36e070120a38e070128a3ae070130a3ce07013ca3ee070144a40e070150a3ee070158a3ce070164a3ae070170a36e07017ca32e07018ca2ee070198a28e0701a8a22e0701b8a1ce0701c4a16e0701d8a10e0701e8a0ce0701f8a06e07020ca00e07021c9fce0702309f6e0702489f2e07025c9eee0702709e8e0702889e4e0702a09e0e0702bc9dce0702d89d8e0702f89d2e0703189cae0703488000000000000000000000000000000000000000001b8d4171b81c0cf273381c0cd274b81c0cd275b81c0ce277381c0d0278b81c0d227cb81c0d527f3bddee070368e04e31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨240,248,160,176,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 14424 :=
  Segment.checked (readColumns 128 0x214e070358a14e070344a14e070330a14e070320a14e070314a14e070304a14e0702f8a14e0702e8a16e0702dca16e0702d0a16e0702c4a16e0702b8a16e0702b0a16e0702a4a16e070298a14e070290a14e070284a14e07027ca12e070274a12e07026ca10e070264a0ee07025ca0ce070254a0ae07024ca08e070244a06e070240a02e070238a00e0702349fce0702309f8e07022c9f4e0702289f2e0702249eee0702209eae07021c9e4e07021c9e0e0702189dce0702149d8e0702149d2e0702149cce0702149c8e0702149c08516ea185b28616aa1c5a0881652245848a15d2305668d173381509227bb81c0d8281381c0d4285381c0d2289381c0cf28c381c0cd28f381c0cb292381c0c9294b81c0c7297381c0c6299b81c0c529c381c0c429e381c0c32a0381c0c22a2381c0c12a4381c0c12a5b81c0c12a7b81c0c12a9381c0c12aab81c0c12ac381c0c22ad381c0c22aeb81c0c32afb81c0c42b1381c0c52b2381c0c62b2b81c0c72b3b81c0c82b4381c0ca2b5381c0cb2b5b81c0cd2b6381c0cf2b6381c0d02b6b81c0d22b6b81c0d32b6b81c0d52b6b81c0d62b6b81c0d82b6b81c0da2b6b81c0db2b6381c0dd2b5b81268b2b538536832b4b99407f2b43a9467c2b33bd4c792b23d150772b13e552752b03f952742af41152722adc2952712abc4550702a9c69d4e07035946704a7491dee0703493e6f4a2cc1e4e07033d367047b381c0cd4b9c0df2e07032d267037e381c0c9479c4dfce07031d1672380b81c0c6439cce08e0703110476383381c0c2284b81c0c0286381c0bd287381c0bb288b81c0b828a381c0b628bb81c0b328d381c0af28eb81c0ab290381c0a7291b81c0a2293b81c09c296381c095299381c08c29d381c0862a1381c0842a4b81c0862) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13501 :=
  Segment.checked (readColumns 128 0x9cb81c07329bb81c06e29ab81c0a5529a8e68e0702914867399381c0a25118ce60e0702814060397b81c09e4f170e5ae0702753a59395b81c09b4d958e52e0702693453393b81c0984c140e48e07025d2e4e391381c0964b12ce3ee0702552a4938e381c0ba5d251284748cb81c0ba5d24d264548ab81c0b95ca492443489381c0b95ca452241486b81c0cc662e17090480fd612e07031d723e381b81c0ce5d0f0dfae07034d783b37b381c0d85f8e8dd6e0703758a393668e05ae381700dc5cae0700dc9d2e0700d89dae0700d89e2e0700d89eae0700dc9f0e0700dc9f8e0700dc9fee0700e0a04e0700e4a0ce0700e4a12e0700e8a18e0700eca1ce0700f4a20e0700f8a24e0700fca28e070104a2ae07010ca2ce070114a2ee07011ca30e070124a32e070130a32e070138a32e070144a30e07014ca2ce070158a2ae070164a26e070174a22e070180a1ce070190a18e07019ca14e0701aca0ee0701bca0ae0701d0a06e0701e0a02e0701f09fee0702049fae0702189f6e07022c9f2e0702409f0e0702549ece07026c9eae0702849e6e07029c9e4e0702b49e0e0702d09dce0702f09d8e0703109cee07033c8000000000000000000000000000000000000001b2ce171381c0c8272b81c0c6274b81c0c5276381c0c5277381c0c6278b81c0c7279b81c0c927b381c0cb27db81c0ce280b81c0d2282bc9e4e07035ce10e5184b81c0dd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨240,248,176,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13730 :=
  Segment.checked (readColumns 128 0x206e07035ca06e070348a06e070338a06e070328a06e07031ca06e07030ca08e070300a08e0702f4a08e0702e8a0ae0702dca0ae0702d0a0ae0702c4a0ce0702b8a0ce0702b0a0ce0702a4a0ce07029ca0ae070290a0ae070288a0ae070280a08e070274a08e07026ca06e070264a06e07025ca04e070254a02e070250a00e0702489fce0702449fae07023c9f8e0702389f4e0702349f0e0702309eee07022c9eae0702289e6e0702249e2e0702209dee07021c9dae07021c9d6e0702189d0e0702189cce0702149c8e0702149c08516f2145b48516b2185a286165a1c5888815e22456a8b173381568e27bb81c0d8281381c0d4285b81c0d1289381c0cf28cb81c0cc28fb81c0ca292b81c0c8295381c0c6297b81c0c429a381c0c329cb81c0c229eb81c0c02a0b81c0bf2a2b81c0be2a4b81c0be2a6b81c0bd2a8381c0bd2a9b81c0bd2ab381c0bd2acb81c0bd2ae381c0be2afb81c0be2b0b81c0bf2b2381c0c02b3381c0c02b4381c0c22b4b81c0c32b5b81c0c52b6381c0c62b6b81c0c82b7381c0ca2b7b81c0cb2b8381c0cd2b8381c0cf2b8b81c0d02b8b81c0d22b8b81c0d42b8b81c0d62b8381c0d82b8381c0da2b7b81c0dc2b7b81c0de2b73806dae41b5ba46d4ed1b43cc6ccf81b23f928862b14112e822afc2d30802ae44dd2e07035528804ac46ddae0703411c824a9c8de0e070334e9b2c7a381c0cb37bb81c0c927cb81c0c727e381c0c527fb81c0c4280b81c0c2282381c0c1283381c0bf284b81c0bd285b81c0bc286b81c0ba288381c0b7289381c0b528ab81c0b328bb81c0b028d381c0ad28eb81c0aa290381c0a6291b81c0a2293b81c09e296b81c09929ab81c09429f381c0932) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13171 :=
  Segment.checked (readColumns 128 0x97381c07b296b81c0ab559d8e5ae0702a55271396381c0a6531b0e56e0702914868395381c0a251190e52e0702814060394381c09f4f974e4ee0702753a59392b81c09b4d958e46e0702693454390b81c0994c944e3ee07025d2e4e38eb81c0bb5da592c4c48d381c0bb5da552a4948bb81c0ba5d251284748a381c0ba5d24d2645488381c0b95ca492443486381c0c25b904e10e0703256e40381381c0cf5c0f8dfae070351763d37ab81c0d85f8f0dd6e070375883b3660e85ac391700e05c8e0700e09d0e0700e09d8e0700dc9e0e0700dc9e8e0700dc9eee0700e09f6e0700e09fce0700e0a02e0700e4a08e0700e8a0ee0700eca14e0700f0a1ae0700f4a20e0700f8a26e0700fca2ae070104a2ee07010ca30e070114a34e07011ca34e070124a36e07012ca38e070134a38e070140a36e07014ca34e070158a32e070164a2ee070170a2ae07017ca24e07018ca20e070198a1ae0701a8a16e0701b8a10e0701c8a0ce0701dca08e0701eca02e0702009fee0702149fae0702289f6e07023c9f2e0702509eee0702689eae0702809e8e0702989e4e0702b09e0e0702cc9dce0702ec9d6e0703109cee07033c8000000000000000000000000000000000000000001c0ce172381c0cb273b81c0ca274b81c0cb275b81c0cc276b81c0ce277b81c0d027b381c0d327ebb9dce070360e02e6181381c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨240,244,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13680 :=
  Segment.checked (readColumns 128 0x206e070354a06e070344a06e070334a06e070324a06e070318a06e070308a06e0702fca06e0702f0a06e0702e4a06e0702d8a06e0702cca06e0702c4a06e0702b8a06e0702b0a06e0702a4a06e07029ca04e070290a04e070288a04e070280a02e070278a00e070270a00e0702689fee0702609fce0702589fae0702549f6e07024c9f4e0702489f2e0702449eee07023c9ece0702389e8e0702349e4e0702309e2e0702309dee07022c9dae0702289d6e0702289d2e0702249cee0702249cae0702209c4e0702209c08816ea205b28916b2285a48b166a305908d160a38572901592485dee0703649fae070350a0ce070340a1ce070338a2ae070330a38e070328a44e070324a4ee07031ca5ae070318a64e070314a6ce070310a76e070310a7ee07030ca86e07030ca8ee07030ca96e07030ca9ce07030caa4e07030caaae070310ab0e070310ab6e070314abce070318ac2e07031cac6e070320acae070324ad0e070328ad2e07032cad6e070330ad8e070338adae07033cadce070340adee070348ae0e07034cae2e070350ae2e070358ae2e07035cae2e070360ae2e070368ae2e07036cae0e070370ae0e070378adee01b73886dae749218ad8eb4c204ad4ef4e1f4ad2f44f9ecacef9501e0acafe509dcac504511d4abf0a511d0ab91273381c0d94f9cd2b11c76381c0d24d1d12a52678381c0cf4a1d5295327a381c0cc471d91eee070329107937d381c0c827eb81c0c627fb81c0c5281381c0c3282381c0c1283b81c0c0284b81c0be286381c0bc287381c0ba288381c0b8289b81c0b628ab81c0b328c381c0b128d381c0ae28eb81c0ab290381c0a8291b81c0a4293381c0a0295b81c09c298b81c09829d381c0942a2381c0922) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13380 :=
  Segment.checked (readColumns 128 0x97381c0ab559d4e5ce0702a15070396b81c0a6531ace5ae0702914867396381c0a25118ce56e070281405f395381c09e4f170e50e0702713858393b81c09b4d954e4ae0702653252392381c0984c13ce44e0702592c4c390381c0954a928e3ae0702e974944a11d236e0702e9749349915230e0702e572924910d22ae0702e5729148905222e0702e17090480fd21ae070301703d384b81c0c75c0f0e08e070335743a37f381c0d25e8e4dece07035d8238376381c0dc638dcda43616e0d45c4e0700d49cce0700d09d4e0700d09dce0700d09e2e0700d09eae0700d09f0e0700d09f8e0700d09fee0700d4a04e0700d8a0ae0700d8a10e0700dca16e0700e0a1ce0700e4a22e0700eca24e0700f0a26e0700f8a28e070100a2ae070108a2ce070110a2ce070118a2ce070124a2ae07012ca2ae070138a28e070144a24e070150a20e07015ca1ce070168a1ae070178a16e070184a12e070194a0ee0701a4a0ae0701b4a06e0701c8a02e0701d8a00e0701ec9fce0701fc9f8e0702109f6e0702289f4e07023c9f0e0702509eee0702689ece0702809eae0702989e8e0702b49e4e0702d09e2e0702ec9dce0703109d4e07033c800000000000000000000000000000000000000001bacf171381c0cb272b81c0c9274381c0c9275381c0ca276381c0cb277381c0cd278b81c0d027c381c0d327f3bddee070360e02e4181381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨244,248,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13675 :=
  Segment.checked (readColumns 128 0x204e07035ca04e070348a04e070338a04e070328a02e07031ca04e07030ca04e070300a04e0702f4a04e0702e8a04e0702dca06e0702d0a06e0702c8a06e0702bca06e0702b0a04e0702a8a04e07029ca04e070294a04e07028ca02e070284a02e070278a00e0702709fee0702689fee0702649fce07025c9fae0702549f8e07024c9f4e0702489f2e0702449f0e0702409ece0702389eae0702349e6e0702309e2e07022c9dee07022c9dce0702289d8e0702249d4e0702249cee0702209cae0702209c6e0702209c08716f21c5b68816ba205a689167a285948b16223457a8e15aa405cce070375569437c381c0d5281b81c0d2285b81c0cf289b81c0cd28cb81c0cb290381c0c9292b81c0c7295b81c0c6298381c0c529ab81c0c429cb81c0c329f381c0c32a1381c0c22a3381c0c22a5381c0c22a6b81c0c22a8b81c0c32aa381c0c32abb81c0c32ad381c0c42aeb81c0c52b0381c0c62b1b81c0c72b2b81c0c82b3b81c0c92b4b81c0ca2b5b81c0cb2b6381c0cc2b7381c0ce2b7b81c0cf2b8381c0d02b8381c0d22b8b81c0d32b9381c0d42b9381c0d62b9381c0d72b9381c0d92b9381c0da2b9381c0db2b8b81c0dd2b8b81c0de2b83806dee41b73a126852b63b132802b5bc5387d2b4bd53c7a2b3bed40782b2c0142762b141942752afc3140742ae459d4e07035136744abc7ddee0703412c754a8ca5e4e07033520764a44d9eae07032d147847c381c0c927db81c0c727f381c0c5280381c0c3281b81c0c2282b81c0c0284381c0be285381c0bd286381c0bb287b81c0b9288b81c0b6289b81c0b428b381c0b228c381c0af28db81c0ac28eb81c0a9290381c0a6291b81c0a2293b81c09e295b81c09a299381c09529e381c0922) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13347 :=
  Segment.checked (readColumns 128 0x25ce0701f0a5ce0702ad5676396b81c0a8541c0e58e0702994c6b396381c0a351998e56e0702854262395381c09f4f978e52e0702793c5b393b81c09c4e15ce4ce0702693454392381c0994c944e44e07025d2e4e390381c0964b130e3ce0702ed76954a925238e0702e974944a11d232e0702e974934991522ce0702e572924910d224e0702e572914890521ee0702fd6c3f385381c0c65b0f4e0ce07032d703b380381c0d05d0e8df2e0703557c39378b81c0da620e0d9a3716b8d85be35172381c035274381c034276381c034278381c034279b81c03427bb81c03427d381c03527eb81c035280381c036282381c036283b81c037284b81c038286381c039287b81c03a289381c03c289b81c03e28a381c03f28ab81c04128b381c04328b381c04528b381c04828b381c04a28ab81c04d28ab81c04f289b81c052289381c056288381c059287381c05c286381c060285381c064284381c067283381c06c282381c070281381c074280b81c07927fb81c07d27eb81c08227e381c08727d381c08d27cb81c09227c381c09827b381c09d27ab81c0a427a381c0aa279b81c0b1278b81c0b8277b81c0c0276381c0ca271b81c0da2000000000000000000000000000000000000000006f3405c6e0703309cae07032c9d0e07032c9d4e0703309d8e0703349dee07033c9e8e0703489f6e0703589feef77b9dcee371b81c0dc580b81c0dd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨248,256,160,176,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 14365 :=
  Segment.checked (readColumns 128 0x84381c0db284381c0d4284381c0d0284381c0cb284381c0c7284381c0c4284381c0c0284381c0bd284b81c0b9284b81c0b6284b81c0b3284b81c0b0284b81c0ad285381c0ab284b81c0a8284b81c0a5284b81c0a3284b81c0a0284381c09e284381c09c283b81c09a283b81c098283381c096282b81c094282381c092281b81c090281381c08f280381c08d27fb81c08c27eb81c08b27db81c08a27d381c08927c381c08827b381c08727a381c086279381c085277b81c085276b81c084275b81c084274381c084273381c083271b81c0832702105ba8416ca145a885167a1859287160a205748a15922c5d6e0703754e9037d381c0d7282381c0d4286381c0d1289b81c0ce28d381c0cc290381c0ca292b81c0c8295b81c0c7298381c0c529a381c0c429cb81c0c329eb81c0c22a0b81c0c12a2b81c0c02a4b81c0c02a6b81c0c02a8381c0bf2a9b81c0c02ab381c0c02acb81c0c02ae381c0c12af381c0c12b0b81c0c22b1b81c0c32b2b81c0c42b3b81c0c62b4381c0c72b5381c0c92b5b81c0ca2b6381c0cc2b6b81c0cd2b7381c0cf2b7381c0d02b7b81c0d22b7b81c0d42b7b81c0d52b7b81c0d72b7b81c0d92b7381c0da2b7381c0dc2b6b81c0de2b63812a882b5b9138822b53a1407e2b4bb5467b2b3bc54a792b2bdd4c772b1bf14e752b0c094e732af41d4e722adc3dc4e0703714c714abc61d4e07035544714a9481dce0703453a714a64a9e4e070339327147ab81c0cc4a9c4df0e070329227137db81c0c9471c8dfce07031d1473380381c0c5431d4e06e07030d0278382b81c0c1284381c0bf285b81c0bd286b81c0bb288381c0b8289381c0b528ab81c0b228c381c0af28db81c0ab28f381c0a7290b81c0a2292381c09c294b81c094297381c08c29ab81c08629f381c0842) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13450 :=
  Segment.checked (readColumns 128 0x274e0701eca70e0701d8a6ce0702a5527239a381c0a7539b4e66e0702954a69398b81c0a351994e60e0702854262397381c09f4f978e58e0702793c5b395381c09c4e160e50e07026d3655393381c0994c948e48e070261304f390b81c0974b934e3ce0702552a4a38db81c0ba5d251284848c381c0ba5d24d264648ab81c0b95ca492444488b81c0b95ca452242486381c0c25b904e10e0703256e3f381381c0cf5c8f8df8e070351763c37a381c0d95f8ecdd0e0703798a3a3670e45b0381700e05cae0700e09d2e0700dc9dae0700dc9e2e0700dc9eae0700dc9f0e0700e09f8e0700e09fee0700e4a04e0700e4a0ae0700e8a10e0700eca16e0700f0a1ce0700f4a22e0700fca26e070100a28e070108a2ce070110a2ee070118a30e070120a32e070128a32e070130a32e07013ca32e070144a32e070150a2ee07015ca2ae070168a26e070174a22e070184a1ee070190a1ae0701a0a14e0701b0a10e0701c0a0ae0701d0a06e0701e0a02e0701f49fee0702089fae07021c9f6e0702309f2e0702449eee0702589ece0702709e8e0702889e6e0702a09e2e0702b89dee0702d49dae0702f49d6e0703189cce07034880000000000000000000000000000000000000001b6d0171381c0cb273381c0c9274b81c0c8276381c0c9277b81c0c9279381c0cb27ab81c0cd27d381c0d0280381c0d42823c9e4e070364e0ee31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨248,256,176,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13711 :=
  Segment.checked (readColumns 128 0x80b81c0db280b81c0d5280381c0d1280381c0cd280381c0c9280381c0c6280b81c0c2280b81c0bf281381c0bc281b81c0b9281b81c0b6281b81c0b3282381c0b0282381c0ad282381c0ab282381c0a8282381c0a6282381c0a3282381c0a1282381c09f281b81c09d281b81c09a281381c098281381c096280b81c094280381c09327fb81c09127eb81c09027e381c08e27db81c08d27cb81c08c27bb81c08b27b381c08a27a381c089279381c088278381c087277381c086276381c086275381c085274381c085272b81c084271b81c0842702105ba8416ca105aa841682145948616121c5768815a2245d6e070375548c37d381c0d74d258e08e070350a18e070344a28e070338a34e070330a40e070324a4ce07031ca58e070314a62e07030ca6ae070308a74e070300a7ce0702fca86e0702f8a8ee0702f4a94e0702f4a9ce0702f0aa2e0702f0aaae0702f0ab0e0702f0ab6e0702f0abae0702f0ac0e0702f4ac6e0702f4acae0702f8acee0702fcad2e070300ad6e070308ad8e07030cadae070314adee07031cae0e070320ae2e070328ae2e070330ae4e070338ae4e07033cae4e070344ae6e07034cae4e070354ae4e07035cae4e070364ae2e07036cae2e070374ae0e01b7b886dae71b63b06d4f11b4bd86cefc1b2c0922872b1429c4e07037126834afc49d2e0703511a854adc65dae07033ceaf2178381c0cd3a94a1e6e070328e97327b381c0c837cb81c0c727e381c0c527f381c0c3280b81c0c2281b81c0c0283381c0bf284381c0bd285381c0bb286381c0b9287b81c0b7288b81c0b5289b81c0b228b381c0b028c381c0ad28db81c0aa28eb81c0a6290381c0a2292381c09e294381c099297b81c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13097 :=
  Segment.checked (readColumns 128 0x96b81c08b296381c084296381c0ae571f0e58e0702ad5675395b81c0a8541c0e54e0702994c6b395381c0a351998e50e0702854262393b81c0a05017ce4ce0702793c5b392381c09c4e160e44e07026d3655390381c0994c948e3ce070261305038e381c0bc5e25d2e4d48cb81c0bb5da592c4b48b381c0bb5da552a49489b81c0ba5d29d4e934991961ee0702fd6844385b81c0c55a10ce0ee07032d6a41380b81c0d05b8fcdf6e070355743e37a381c0d95f8f4dd0e0703798a3c3670ec5ae3a1700e45c8e0700e49d0e0700e49d8e0700e09e0e0700e09e8e0700e09eee0700e49f4e0700e49fce0700e4a02e0700e8a08e0700eca0ee0700f0a14e0700f4a1ae0700f8a20e0700fca24e070100a2ae070108a2ee07010ca32e070114a34e07011ca36e070124a38e070130a38e070138a3ae070144a38e07014ca36e070158a32e070164a2ee070174a2ae070180a26e070190a20e07019ca1ce0701aca16e0701bca12e0701cca0ce0701dca08e0701f0a02e0702049fee0702149fae0702289f6e0702409f2e0702549eee07026c9eae0702849e6e07029c9e2e0702b89dee0702d49dae0702f49d4e0703189cce07034880000000000000000000000000000000000000000001c0d0172381c0ce273b81c0ce275381c0ce276381c0d0277b81c0d227b381c0d527e3b9dce070368e00e31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨248,252,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13653 :=
  Segment.checked (readColumns 128 0x80381c0d9280b81c0d4280381c0d0280381c0cc280381c0c8280381c0c5280381c0c1280b81c0be280b81c0bb280b81c0b8281381c0b5281381c0b2281381c0b0281381c0ad281381c0ab281381c0a8280b81c0a6280b81c0a3280b81c0a1280381c09f280381c09d27fb81c09b27f381c09927f381c09727eb81c09527e381c09427d381c09227cb81c09127c381c09027b381c08e27ab81c08d279b81c08c279381c08b278381c08a277381c08a276381c089275381c088274381c088273381c087272381c087271381c08726fa1c5b88716ca1c5aa88168a245988a163a2c5808c15ca3856290179b81c0d74fa68dfee07034ca10e070340a20e070334a2ee07032ca3ae070324a46e070320a52e070318a5ce070314a66e070310a70e07030ca78e07030ca82e070308a8ae070308a92e070308a98e070308aa0e070308aa6e070308aace07030cab4e07030cabae070310abee070314ac4e070314ac8e070318acee07031cad2e070320ad6e070328ad8e07032cadce070330adee070338ae0e07033cae2e070344ae4e070348ae4e07034cae6e070354ae6e070358ae6e07035cae6e070364ae6e070368ae4e070370ae4e070374ae2e01b83846dee51b73a528842b6bb5327f2b5bc9387c2b4bdd3c7a2b3bf13e782b2c0940762b141d40752afc45cee07035d3a754adc69dae0703452e754abc8de0e07033924764a84b1e6e07033118784a24f1ece070329087c47cb81c0c827e381c0c627fb81c0c4280b81c0c2282381c0c1283381c0bf284b81c0bd285b81c0bb286b81c0b9287b81c0b7289381c0b528a381c0b328b381c0b028cb81c0ad28db81c0ab28f381c0a7290381c0a4291b81c0a0293b81c09c296381c097299b81c0932) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13310 :=
  Segment.checked (readColumns 128 0x25ce070218a5ae0701f8a5ae0702ad5676396381c0a8541c0e58e0702954a6a395b81c0a351998e54e0702854262394b81c09f4f978e50e0702753a5a393381c09c4e15ce4ae0702693454391b81c0994c944e42e07025d2e4e38fb81c0bb5da592c4b48eb81c0bb5da552a4948d381c0ba5d24d264648bb81c0b95ca49244448a381c0b95ca452242488381c0bd5a100e18e070311683e384381c0c95b0f4e04e070339703b37e381c0d35e0e8deae0703618239374b81c0dd640e0da63716e0d85c4e0700d89cce0700d49d4e0700d49dce0700d49e2e0700d49eae0700d49f0e0700d49f6e0700d49fee0700d8a04e0700d8a0ae0700dca10e0700e0a16e0700e4a1ae0700e8a20e0700f0a26e0700f4a28e0700fca2ae070104a2ce07010ca2ce070114a2ce07011ca2ce070124a2ce070130a2ce070138a28e070144a26e070150a22e070160a1ee07016ca1ae070178a16e070188a12e070198a0ee0701a8a0ae0701b8a06e0701c8a04e0701dca00e0701ec9fce0702009f8e0702149f6e0702289f4e0702409f0e0702549eee07026c9ece0702849e8e07029c9e6e0702b89e4e0702d49e0e0702f09dae0703149d0e0703448000000000000000000000000000000000000000001bed1171b81c0cd273381c0cc274381c0cd275b81c0ce276b81c0cf278b81c0d227c381c0d527ebb9dce070368e00e11) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨252,256,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13657 :=
  Segment.checked (readColumns 128 0x7fb81c0db27fb81c0d627fb81c0d127fb81c0cd27fb81c0c927fb81c0c627fb81c0c227fb81c0bf280381c0bc280381c0b9280381c0b6280b81c0b3280b81c0b1280b81c0ae280b81c0ab280b81c0a9280b81c0a6280b81c0a4280381c0a2280381c0a027fb81c09d27fb81c09b27f381c09927eb81c09727eb81c09627e381c09427db81c09227cb81c09127c381c09027bb81c08e27ab81c08d27a381c08c279381c08b278381c08a277b81c089276b81c089275b81c088274b81c088273b81c087272b81c087271381c0862702185ba8616d2185ae87169a1c59e88164a245868b15e23056a8e176381c0db55248df6e070350a0ae070344a1ae070338a28e070330a36e070328a42e070320a4ee07031ca58e070314a62e070310a6ce07030ca76e070308a7ee070308a86e070304a8ee070304a96e070304a9ee070304aa4e070304aace070308ab2e070308ab8e07030cabee07030cac2e070310ac8e070314acce070318ad2e07031cad6e070320ad8e070328adce07032cadee070330ae0e070338ae2e07033cae4e070344ae6e070348ae6e07034cae8e070354ae8e070358ae8e070360ae8e070364ae6e070368ae6e070370ae4e070374ae4e01b8b886e0e61b73a928832b6bbd327f2b5bcd387c2b4be13a7a2b3bf93c782b2c0d3e762b142dc6e0703713c754afc51d6e07034d32764adc75dce07033d28774ab499e4e0703351c784a7cbdeae0703290e7b47c381c0c827db81c0c627eb81c0c5280381c0c3281381c0c1282b81c0c0283b81c0be284b81c0bc286381c0ba287381c0b8288381c0b6289381c0b428a381c0b128bb81c0af28cb81c0ac28db81c0a928f381c0a5290b81c0a2292381c09d293b81c099296b81c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13257 :=
  Segment.checked (readColumns 128 0x96b81c08e296b81c08a296b81c081296381c0ab559d8e58e0702a1506f395b81c0a5529a8e54e07028d4665394b81c0a150984e50e07027d3e5d393b81c09d4e968e4ae07026d3656392381c09a4d14ce44e0702613050390381c0bc5e25d2e4d48eb81c0bb5da592c4b48db81c0ba5d251284848c381c0ba5d24d264648ab81c0b95ca994c9249111624e0702f16442387381c0c359100e12e070321683e382b81c0cd5b0f4dfee070345743b37c381c0d65f0e8ddee07036d8a393670e05b0371700d85c8e0700d89d0e0700d49d8e0700d49dee0700d49e6e0700d49ece0700d49f4e0700d89fae0700d8a00e0700dca06e0700dca0ce0700e0a12e0700e4a18e0700e8a1ce0700eca22e0700f4a26e0700f8a2ae070100a2ce070108a2ce070110a2ee070118a2ee070120a2ee07012ca2ce070134a2ae070140a28e07014ca24e070158a22e070168a1ee070174a1ae070184a16e070190a12e0701a0a0ee0701b0a0ae0701c0a06e0701d4a02e0701e49fee0701f89fae07020c9f8e0702209f4e0702349f2e07024c9eee0702609ece0702789eae0702909e8e0702ac9e4e0702c89e2e0702e49dce0703089d6e07033080000000000000000000000000000000000000000001c0d2171b81c0cf273381c0ce274b81c0ce275b81c0cf277381c0d127a381c0d427d381c0d827f389c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨240,256,160,192,73728,98304⟩ := (cutF 86016 (cutA 248 (cutF 79872 (cutB 176 b0_ok b1_ok) (cutB 176 b2_ok b3_ok)) (cutF 79872 (cutB 176 b4_ok b5_ok) (cutB 176 b6_ok b7_ok))) (cutA 248 (cutF 92160 (cutB 176 b8_ok b9_ok) (cutA 244 b10_ok b11_ok)) (cutF 92160 (cutB 176 b12_ok b13_ok) (cutA 252 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
