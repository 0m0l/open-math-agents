import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
def b0 : Box := ⟨160,168,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 64 7830 :=
  Segment.checked (readColumns 64 0xae381c0b52af381c0b52b0381c0b62b1b81c0b72b2381c0b92b3381c0bb2b3b81c0bc2b4b81c0be2b5381c0c02b5b81c0c22b5b81c0c52b6381c0c72b6381c0c92b6b81c0cb2b6b81c0ce2b6b81c0d02b6b81c0d22b6381c0d52b6381c0d72b5b81c0da2b5381c0dd2b4b806d0e41b3ba06caee1b1bd06c2fa1afc046bb071ad43c6ad1974381c0d33a8c89d8e070334e952c77b81c0c8379381c0c527a381c0c327bb81c0c127cb81c0bf27db81c0bd27f381c0bc280381c0bb281381c0ba282b81c0b9283b81c0b8284b81c0b8285b81c0b7286b81c0b7287b81c0b6288b81c0b6289b81c0b528ab81c0b528bb81c0b528cb81c0b428db81c0b428f381c0b3291b81c0b3295381c0b229d4361ae0702c4e8d1389b81c0b13a745e2ee0702c0ea7198cb81c0b03ac47238e0702bceb91e8f381c0ae3b048240e0702b8ec92291381c0ad3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c64 : Segment b0 64 128 5240 :=
  Segment.checked (readColumns 64 0x78b81c0d1278b81c0ce279381c0cc279b81c0c927a381c0c627ab81c0c427ab81c0c127b381c0be27b381c0bc27bb81c0b927bb81c0b727c381c0b427c381c0b227c381c0b027c381c0ad27c381c0ab27c381c0a927bb81c0a727bb81c0a527b381c0a427ab81c0a227a381c0a0279b81c09f279381c09e278b81c09c278381c09b277b81c09a276b81c099276381c098275381c097274381c096273381c095272381c095271381c0942702505ba9416ca505a894167a5058e9415f25057094172b815c9727b381c0da280381c0d6284b81c0d3288381c0d028bb81c0cd28eb81c0ca291b81c0c8294381c0c5296b81c0c2299381c0c029b381c0be29db81c0bc29fb81c0ba2a1b81c0b82a3381c0b72a5381c0b62a6b81c0b52a8b81c0b52aa381c0b42abb81c0b42acb81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 192 1763 :=
  Segment.checked (readColumns 64 0x77381c0bb275b81c0c4273381c0cf29a46c66d1419b43866b0919a410668ff199bf0664f9198bd8660f4197bc865af11963c0656ee194bb8650ed1933b0648ec191bb0642ec18fbb063aec18dbb0630ed18b3b4628ee188bbc61af11853c860af517f3ec4000000000001bac91703205c0c81703245c0cb1703385c0d217035c4000001cae1175b81c0dc276b81c0d8277b81c0d52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c192 : Segment b0 192 256 11305 :=
  Segment.checked (readColumns 64 0x226e0702753a59389381c09b4d958e24e0702693453388b81c0984c140e20e07025d2e4e387b81c0964b12ce1ce0702552a49386381c0944a11ce14e0702e974934991520ee0702e572924910d208e0702e5729148905202e07033198b85c241204057eb81c0cc628f8df0e070351883d379381c0d9630f0dd2e070379943a3688e45ba39171b81c038274381c038276381c037278381c03727a381c03727bb81c03727db81c03727f381c038280b81c038282381c039283b81c03a285381c03a286b81c03b287b81c03d289381c03e28a381c03f28b381c04128c381c04328d381c04428e381c04628f381c04928fb81c04b290b81c04d291381c050291b81c052291381c055290b81c05828fb81c05b28eb81c05f28db81c06228c381c06628ab81c06a289b81c06e288381c072286b81c077285381c07b283b81c080282381c085281381c08a27fb81c08f27e381c09427d381c09a27c381c0a027ab81c0a6279b81c0ad278381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join (Segment.join b0c0 b0c64 (by decide) (by decide)) (Segment.join b0c128 b0c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b1 : Box := ⟨160,168,272,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 64 7913 :=
  Segment.checked (readColumns 64 0xaeb81c0b02b0381c0b12b1381c0b22b2381c0b32b3381c0b52b4381c0b62b4b81c0b82b5381c0ba2b6381c0bc2b6b81c0bf2b6b81c0c12b7381c0c32b7b81c0c52b7b81c0c82b7b81c0ca2b8381c0cd2b8381c0cf2b7b81c0d22b7b81c0d42b7b81c0d72b7381c0da2b6b81c0dd2b63806d6e41b53a46d0ef1b3bd46cafc1b1c0c6c10b1aec51cee070348eb31c75b81c0cc3aac91dce07031ce9f2d78b81c0c33a24e9e6e070300deae0702f89f0e0702f09f4e0702e89f8e0702e49fce0702e0a00e0702dca04e0702d8a08e0702d4a0ce0702d0a10e0702d0a14e0702d0a18e0702cca1ce0702cca20e0702cca22e0702cca24e0702cca28e0702cca2ae0702d0a2ce0702d0a30e0702d0a34e0702d0a38e0702d0a3ce0702d0a48e0702d0a95158ab81c0b33a8c6230e0702cceaf1b8db81c0b33adc763ae0702c8ebf1f8fb81c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c64 : Segment b1 64 128 4736 :=
  Segment.checked (readColumns 64 0x703605cae0703489cee07033c9d2e07032c9d4e0703209d6e0703149d8e0703089dae0702fc9dce0702f09dee0702e89e0e0702dc9e0e0702d09e2e0702c89e2e0702bc9e2e0702b49e2e0702ac9e0e0702a49e0e0702a09dee0702989dee0702909dce0702889dae0702849d8e07027c9d6e0702789d4e0702749d2e0702709cee07026c9cce0702689c8e0702649c4e0702609c09816f25c5b69716ba585a696166a5858a9615ea5856c96172b81589927b381c0da280381c0d6284b81c0d3288b81c0d028bb81c0cd28eb81c0ca291b81c0c7294b81c0c4297381c0c1299b81c0be29bb81c0bb29db81c0b92a0381c0b72a2381c0b52a3b81c0b32a5b81c0b22a7381c0b12a9381c0b02aab81c0b02ac381c0b02ad381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 192 2560 :=
  Segment.checked (readColumns 64 0x1dce0702ec9d4e070310a732073381c0cf39e45467b0e19ec246790319e3f4676f919d3d4672f219cbbc670ed19bbac66ce919ab9c666e6199394662e3197b8865ce2196b84656e0194b80650e0193380648e0191380640e018f380636e018cb8062ce118a384622e218738c618e4184b9460ce6181b9c600e817e3a45f2eb179bb8400001b8d01703405c0d21703545c0d910000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c192 : Segment b1 192 256 11141 :=
  Segment.checked (readColumns 64 0x21ce07027d3e5d387381c09d4e968e1ae0702713857386b81c09a4d150e18e0702653251385b81c0bc5e261304f485381c0bc5e25d2e4d484b81c0bb5da552a4a483b81c0ba5d2512848482b81c0ba5d24d2646481381c0cd66ae57292491115fee07031d864237db81c0cf60904deee070355843f378b81c0da628f8dd2e070379923d3688f05b83b171b81c03a273b81c03a275b81c039277381c039279381c03927b381c03927cb81c03927e381c03927fb81c03a281381c03a282b81c03b284381c03c285381c03d286b81c03e287b81c03f288b81c04028a381c04228b381c04328c381c04528cb81c04728db81c04928eb81c04b28f381c04e28fb81c050290381c053290381c055290381c058290381c05b28fb81c05f28eb81c06228db81c06628c381c06928ab81c06d289381c072287b81c076286381c07a284b81c07f283381c084281b81c089280381c08e27f381c09327db81c09927c381c09f27b381c0a5279b81c0ac278381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join (Segment.join b1c0 b1c64 (by decide) (by decide)) (Segment.join b1c128 b1c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b2 : Box := ⟨168,176,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 64 7891 :=
  Segment.checked (readColumns 64 0x2b6e0702ccabae0702d0ac0e0702d0ac4e0702d4ac8e0702d8acce0702e0acee0702e8ad2e0702ecad4e0702f4ad6e0702fcad8e070304adae070310adce070318adce070320adce070328adee070334adee07033cadce070348adce070350adce07035cadae070364ad8e070370ad6e01b53886d2e71b43b06ccf21b23e46c4ff1b04186bb0e71381c0dc3acc5dd0e070344eab2076381c0cc3a7ca5dee070320e8d3478b81c0c437a381c0c227b381c0c027cb81c0be27db81c0bd27eb81c0bb280381c0ba281381c0b9282381c0b8283381c0b8284381c0b7285381c0b6286381c0b6287381c0b5288381c0b5289381c0b528a381c0b428ab81c0b428bb81c0b428cb81c0b328db81c0b328f381c0b2290b81c0b2293b81c0b129f43e1ee0702c4e95158ab81c0b03a846230e0702c0ead1b8db81c0af3ad4763ae0702bcebd1f8fb81c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c64 : Segment b2 64 128 5087 :=
  Segment.checked (readColumns 64 0x76381c0d4277381c0d1277b81c0ce278381c0cc278b81c0c9279381c0c6279381c0c3279b81c0c127a381c0be27a381c0bc27ab81c0b927ab81c0b727b381c0b427b381c0b227b381c0b027b381c0ad27b381c0ab27b381c0a927b381c0a727ab81c0a527a381c0a327a381c0a2279b81c0a0279381c09f278b81c09d278381c09c277b81c09b276b81c099276381c098275381c097274b81c096273b81c096272b81c095271b81c0952702505bc9416da4c5ae9316924c5989316224c5789415aa505d4e070379549737c381c0d9281381c0d5285b81c0d2289381c0cf28c381c0cc28fb81c0ca292381c0c7295381c0c4297b81c0c1299b81c0bf29c381c0bd29e381c0bb2a0381c0b92a2381c0b72a4381c0b62a5b81c0b52a7b81c0b42a9381c0b32aab81c0b32ac381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 192 1857 :=
  Segment.checked (readColumns 64 0x78381c0b5276b81c0bd275381c0c629749dcae070348e6b1819b44866d0c19ac186690119a3f4666fa1993dc662f41983c865ef01973bc658ed195bb0654eb1943ac64eea192ba8646e9190ba463ee918eba4636e918cba862eea18abac624ec187bb4616ef1843c0606f317ebdc4000000000001bccc17032c5c0cc1703385c0d01703505c0d91000000074381c0dc275b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c192 : Segment b2 192 256 11314 :=
  Segment.checked (readColumns 64 0x224e07027d3e5e389381c09e4f16ce24e0702713858388b81c09b4d954e20e0702653252387b81c0984c13ce1ce07025d2e4d386b81c0bb5da552a4a485b81c0ba5d2512848484b81c0ba5d24d2646483381c0b95ca492444481b81c0b95ca452242480381c0c761904df8e070341823f37bb81c0d5610f8de0e0703698a3d373b81943b2698e85bc3a172381c039274381c039276381c038278381c038279b81c03827bb81c03827d381c03827eb81c039280b81c039282381c03a283381c03a284b81c03b286381c03c287381c03d288b81c03f289b81c04028ab81c04228bb81c04328cb81c04528db81c04728eb81c04928f381c04b290381c04e290b81c050291381c053291381c056290b81c05928fb81c05c28eb81c05f28db81c06328c381c06728ab81c06b289381c06f288381c073286b81c077285381c07c283b81c080282381c085280b81c08a27fb81c09027e381c09527d381c09b27bb81c0a127ab81c0a7279381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join (Segment.join b2c0 b2c64 (by decide) (by decide)) (Segment.join b2c128 b2c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b3 : Box := ⟨168,176,272,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 64 7981 :=
  Segment.checked (readColumns 64 0x2b8e0702bcabce0702bcac2e0702c0ac6e0702c4acae0702c8acee0702d0ad2e0702d4ad4e0702dcad8e0702e4adae0702ecadce0702f8adee070300ae0e070308ae0e070310ae2e07031cae2e070324ae2e070330ae2e070338ae2e070344ae2e070350ae0e070358ae0e070364adee070370adce01b6b8c6d8e81b53b86d2f41b3bf06cb021b1c2dc0dc2b044dd0e070344eb91b75b81c0ca3ac489dce070318ea72a78b81c0c23a64cde6e070300deae0702f49f0e0702ec9f4e0702e89f8e0702e09fce0702dca00e0702d8a04e0702d4a08e0702d4a0ce0702d0a10e0702cca12e0702cca16e0702c8a1ae0702c8a1ee0702c8a20e0702c8a22e0702c8a26e0702c8a28e0702cca2ae0702cca2ce0702cca2ee0702cca30e0702cca32e0702cca36e0702cca85368fb81c0b33a6cc663168b381c0b34aa46a34e0702cceb31c8e381c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c64 : Segment b3 64 128 4518 :=
  Segment.checked (readColumns 64 0x703545c8e0703409cce0703309cee0703249d2e0703149d4e0703089d6e0702fc9d8e0702f49dae0702e89dae0702dc9dce0702d09dce0702c89dee0702c09dee0702b49dce0702ac9dce0702a89dce0702a09dae0702989dae0702909d8e0702889d6e0702849d6e07027c9d4e0702789d0e0702749cee07026c9cce0702689c8e0702689c6e0702649c09816fa5c5b89716ca5c5aa96168a58594961612585769615a2585d4e0703794e9b37c381c0d9281381c0d5285b81c0d2289381c0cf28cb81c0cc28fb81c0c9292b81c0c6295381c0c3297b81c0c029a381c0bd29c381c0bb29eb81c0b82a0b81c0b62a2b81c0b42a4b81c0b22a6381c0b12a8381c0b02a9b81c0af2ab381c0af2acb81c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 192 2690 :=
  Segment.checked (readColumns 64 0x78381c0b4276b81c0bc299cadd4e070318e751d72b81c0d239e44c6790d19e41c6790119dbec676f719d3cc672f019c3b4670eb19bba466ce719a398666e419938c662e2197b8465ce0196380656e0194b81c0de294381c0de293381c0de292381c0de291381c0de290381c0de28f381c0de28db81c0de28cb8062ce018a380622e0187b80618e1184b8860ce3182390602e517f3985f4e817bba45e4ec1000006e3545c0d417035c5c0da1000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c192 : Segment b3 192 256 11119 :=
  Segment.checked (readColumns 64 0x87381c0a25118ce1ae070281405f386b81c09e4f170e1ae0702753a59386381c0be5f26d3656485b81c0bd5ea693453485381c0bc5e2613050484b81c0bc5e25d2e4e484381c0bb5da592c4c483381c0bb5da552a49482381c0cd66ae974944a11d602e0703197c4537f381c0cc5f110df4e0703497e4237b381c0d660904de0e07036d883f373381943e2690f45ba3c171b81c03b273b81c03b275b81c03a277381c03a279381c03a27ab81c03a27c381c03a27db81c03a27fb81c03a280b81c03b282381c03c283b81c03c284b81c03d286381c03e287381c040288381c041289b81c04328ab81c04428bb81c04628c381c04828d381c04a28e381c04c28eb81c04e28f381c05128fb81c05328fb81c05628fb81c05928f381c05c28f381c05f28eb81c06328db81c06628c381c06a28ab81c06e289381c072287b81c077286381c07b284b81c080283381c085281b81c08a280381c08f27eb81c09427d381c09a27c381c0a027ab81c0a6279b81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join (Segment.join b3c0 b3c64 (by decide) (by decide)) (Segment.join b3c128 b3c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b4 : Box := ⟨160,168,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 64 8124 :=
  Segment.checked (readColumns 64 0xaf381c0ab2b0381c0ac2b1b81c0ad2b2b81c0ae2b3b81c0b12b4b81c0b32b5381c0b52b6381c0b72b6b81c0b92b7381c0bc2b7b81c0be2b8381c0c12b8b81c0c32b8b81c0c52b9381c0c82b9381c0ca2b9381c0cd2b9381c0d02b9381c0d22b9381c0d52b8b81c0d72b8b81c0da2b8381c0dd2b7b806dce41b6ba46d8ef1b53d46d2fb1b3c106c90d73381c0d13b1455d4e070328ebd1c76b81c0c53adc89dee070300eaf2979381c0bd3a8cc5e8e0702e8e8f3d7b381c0b837c381c0b627d381c0b427e381c0b327f381c0b2280381c0b1280b81c0b0281b81c0af282b81c0af283b81c0ae284381c0ad285381c0ad286381c0ad287381c0ad287b81c0ad288381c0ad289381c0ad289b81c0ae28a381c0ae28ab81c0b028ab81c0b128b381c0b228b381c0b328b381c0b42a3cd22ce0702d4e9d2b8b381c0b63a9c8e30e0702dceb11c8e381c0b73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c64 : Segment b4 64 128 4089 :=
  Segment.checked (readColumns 64 0x1b6c716fb045c0bd171381c0ba271b81c0b7272381c0b4272381c0b1272381c0ae272b81c0ac272b81c0a9272b81c0a7272381c0a5272381c0a3271b81c0a1271b81c0a0271381c09e2702745be9b16f2685b89916ca605ae97169a5859e95164a505869315ea4c5cce05a2509eee0703655497380b81c0d6285381c0d3288b81c0d028c381c0cc28f381c0c9292381c0c5294b81c0c1297b81c0bd29a381c0b829c381c0b429eb81c0b12a0b81c0ae2a2b81c0ac2a4381c0ab2a6381c0aa2a7b81c0a92a9381c0a92ab381c0a92ac381c0aa2adb81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 192 3502 :=
  Segment.checked (readColumns 64 0x2872077381c0b93a2c65d6e070308e8d1273381c0ce3a3c2468f021a3bf468ef71a33cc68aef1a2bb0688e91a1b98684e41a0b88680e019fb8067ce070378a78e070370a76e07036ca74e07036ca70e070368a6ee070364a6ae070364a66e070360a64e070360a60e070360a5ce07035ca58e07035ca54e07035ca50e070360a4ae070360a46e070360a40e070364a3ae070364a36e070368a30e070368a2ae07036ca24e070370a1ee070370a18e070374a12e070378a0ce070378a06e01803805fae017d3805ece0179b845d8e61000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c192 : Segment b4 192 256 10736 :=
  Segment.checked (readColumns 64 0x210e07030984a35199520ee07030582b158a854261583381c0c0602c1609f4f97960ae0702fd7eaf57a793c5b582381c0bf5fadd6eae572753a59682381c0b859158e06e0702f16653381381c0c159944e00e0703156a4f37fb81c0c95b134dfae070331704b37db81c0d05d124df0e070351784737a381c0d75f914ddee07036d8644374381c0de64108da24116d1005c03f172381c03f274381c03e275b81c03e277381c03d278b81c03d27a381c03d27b381c03d27cb81c03d27e381c03e27f381c03e280b81c03f281b81c040283381c041284381c042285381c043286b81c044287b81c046288b81c047289b81c04928ab81c04b28bb81c04d28cb81c04f28db81c05128eb81c05428eb81c05628f381c05928f381c05c28f381c05f28f381c06228f381c06628eb81c06928e381c06d28d381c07028c381c07428ab81c078288381c07d286381c082284381c087282b81c08c280b81c09127f381c09727db81c09d27c381c0a329ecb5eae0702a8e832679381c0b13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join (Segment.join b4c0 b4c64 (by decide) (by decide)) (Segment.join b4c128 b4c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b5 : Box := ⟨160,168,288,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 64 8244 :=
  Segment.checked (readColumns 64 0x2c0e0702b4ac4e0702b8acae0702bcacee0702c0ad2e0702c8ad6e0702d0ad8e0702d8adce0702e4adee0702ecae0e0702f4ae2e0702fcae4e070308ae6e070310ae6e07031cae8e070324ae8e07032cae8e070338ae8e070340ae8e07034cae8e070358ae6e070360ae6e07036cae4e070378ae2e11b83946deea1b73c06d8f61b5bf46d3051b3439cee070340ec71675b81c0c93b0475dce070310eb92478381c0c03ac4ade6e0702f0ea5337ab81c0ba3a3d01eee0702dcdf2e0702d49f6e0702cc9fae0702c89fee0702c4a02e0702bca06e0702b8a0ae0702b8a0ee0702b4a10e0702b0a14e0702b0a18e0702aca1ce0702aca20e0702aca22e0702aca24e0702aca28e0702aca2ae0702b0a2ce0702b0a2ee0702b8a2ee0702bca2ee0702c0a2ee0702c8a2ee0702cca95358bb81c0b43a8cb630e0702d4ead258c381c0b53ad4763afe7f381c0b64) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c64 : Segment b5 64 128 3721 :=
  Segment.checked (readColumns 64 0x1a8c916cb0c5b6be16eae85bcb716fad05c0b11702bc5c0ac1702a85c0a816fa985bca416ea8c5b8a116da805b29e16ba745aa9c16926c59c9a1652685889915f260570981733815e9a27bb81c0d9281381c0d6285381c0d3289381c0d028cb81c0cd28fb81c0c9292b81c0c6295b81c0c2298381c0bf29ab81c0bb29d381c0b729f381c0b42a1381c0b22a3381c0b02a5381c0ae2a6b81c0ad2a8b81c0ad2aa381c0ac2abb81c0ac2ad381c0ac2aeb81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 192 3381 :=
  Segment.checked (readColumns 64 0xa0491dee0702e0e851d76381c0c13a2455cee070334e8b0c1a341868b001a2bec688f61a23c8686ef1a13b0682ea1a0b9c680e519fb8c67ce219e380676e019d381c0de29cb81c0dd29bb81c0dc29b381c0dc29a381c0db299b81c0da298b81c0da297b81c0da296b81c0d9296381c0d9295381c0d9293b81c0d9292b81c0da291381c0da290381c0da28eb81c0db28db81c0db28c381c0db28ab81c0dc289381c0dd288381c0dd286b81c0de285381c0de283b80608e0180b805fce017db805eee017a3845dce61000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c192 : Segment b5 192 256 10751 :=
  Segment.checked (readColumns 64 0x212e07030582a150989210e07030180b058281405f583b81c0bf5fabd5e9e4f17160ce0702fd7eae572753a59582b81c0b457158e08e0702e55e53381b81c0bd58144e04e070305624e380b81c0c559930dfee070325684a37eb81c0cc5b120df6e070341724637c381c0d45d910de8e07035d7c43378381c0db61104dd0e07037990403680fc5b43e1700f45c8e0700f09cee0700f09d4e0700ec9dae0700ec9e0e0700ec9e6e0700ec9ece0700ec9f0e0700ec9f6e0700ec9fae0700f0a00e0700f0a04e0700f4a0ae0700f8a0ee0700fca12e070100a16e070108a1ae07010ca1ee070114a22e07011ca26e070124a2ae07012ca2ee070134a32e07013ca34e070148a34e070150a36e07015ca36e070168a36e070174a36e070180a34e070190a32e07019ca30e0701aca2ee0701bca2ae0701cca24e0701dca1ce0701f0a16e070200a0ee070214a08e07022ca02e0702409fce0702589f6e0702709f0e0702889eae0702a4a792d79381c0b03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join (Segment.join b5c0 b5c64 (by decide) (by decide)) (Segment.join b5c128 b5c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b6 : Box := ⟨168,176,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 64 8237 :=
  Segment.checked (readColumns 64 0x2bae0702a4abee0702a8ac4e0702acac8e0702b0acce0702b4ad0e0702bcad4e0702c8ad8e0702d0adae0702d8adce0702e0ae0e0702ecae2e0702f4ae4e070300ae4e070308ae6e070314ae6e07031cae8e070328ae8e070330ae8e07033cae8e070344ae8e070350ae6e07035cae6e070368ae4e070370ae2e01b838c6dee81b73b86daf51b5bec6d3047036cacf0d73b81c0cf3b2451d4e070320ec31b76b81c0c43af485e0e070300eb52779381c0bc3aacb9e8e0702e4e9f367b381c0b737c381c0b527d381c0b327e381c0b227f381c0b1280381c0b0280b81c0af281b81c0ae282b81c0ae283b81c0ad284381c0ad285381c0ac286381c0ac286b81c0ac287b81c0ac288381c0ac288b81c0ac289b81c0ad28a381c0ad28a381c0ae28a381c0b028a381c0b128a381c0b228a381c0b3289b81c0b42a54ce26e0702d4ea12b89b81c0b63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c64 : Segment b6 64 128 3854 :=
  Segment.checked (readColumns 64 0x1a4ce16d3105bac016faf05c0b81702d45c4e0702c89c4e0702bc9c6e0702b49c6e0702a89c6e0702a09c6e0702989c4e0702909c4e0702889c0a017027c5be9d16ea705b89a16d2645ae9816a25c5a29616625458c9416025057493175b81c0dd58a54df2e0703654a99381b81c0d5285b81c0d2289381c0cf28cb81c0cc28fb81c0c9292b81c0c5295b81c0c1298381c0bd29ab81c0b829d381c0b329f381c0af2a1381c0ac2a3381c0ab2a5381c0a92a6b81c0a82a8381c0a82aa381c0a82abb81c0a82ad381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 192 3649 :=
  Segment.checked (readColumns 64 0x2832578b81c0b23a1c79dce0702e8e8b1875381c0c43a3441cae070344e8f071a3c0468efb1a33d868cf11a2bb4688ea1a1b9c686e51a138c682e11a038067ce070378a7ae070374a78e07036ca76e070368a72e070368a70e070364a6ce070360a6ae07035ca66e07035ca62e07035ca60e070358a5ce070358a58e070358a54e070358a50e070358a4ae070358a44e07035ca40e07035ca3ae070360a34e070364a30e070364a2ae070368a24e070368a1ee07036ca18e070370a12e070374a0ee070374a08e070378a00e0703789fae017d3805eee0179b805e0e0100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c192 : Segment b6 192 256 10491 :=
  Segment.checked (readColumns 64 0x84b81c0ae4d1ace10e0702c53a67383b81c0b350190e0ce0702d94661382b81c0b952978e08e0702f1505b381b81c0bf55160e04e0703095855380b81c0c55714cdfee070321625037f381c0cb59938df8e0703396a4c37d381c0d25c128deee0703557648379b81c0d85f91cddce07036d864537338192442691085b6411701045c8e0701009cee0700fc9d4e0700fc9dae0700f89e0e0700f89e6e0700f89eae0700f89f0e0700f89f6e0700fc9fae0700fca00e070100a04e070104a0ae070104a0ee07010ca12e070110a16e070114a1ce070118a20e070120a24e070128a28e070130a2ce070138a30e070140a32e070148a36e070150a36e07015ca38e070168a38e070174a38e070180a38e07018ca38e07019ca36e0701a8a34e0701b8a30e0701c4a2ce0701d4a28e0701e4a20e0701f8a18e07020ca10e07021ca08e070234a02e0702489fce0702609f4e0702789eee070290a7d2b7a381c0ab3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join (Segment.join b6c0 b6c64 (by decide) (by decide)) (Segment.join b6c128 b6c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b7 : Box := ⟨168,176,288,304,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 64 8803 :=
  Segment.checked (readColumns 64 0xafb81c0a82b0b81c0a92b2381c0aa2b3381c0aa2b4381c0ac2b5381c0ae2b6381c0b02b7381c0b22b7b81c0b42b8381c0b72b9381c0b92b9b81c0bc2ba381c0be2ba381c0c12bab81c0c32bab81c0c62bb381c0c82bb381c0cb2bb381c0ce2bb381c0d12bb381c0d42bab81c0d72bab81c0da2ba381c0dd2b9b806e4e41b8ba86e0ef1b7bd86dafc1b5c15c0db2b4c35d0e070338ecd1376381c0c73b2465dee070308ec31f79381c0bd3aec95eae0702e8eb32b7c381c0b73aa4c5f4e0702d0e9b397e381c0b237fb81c0b0280b81c0af281b81c0ad282b81c0ac283b81c0ab284b81c0aa285381c0aa286381c0a9287381c0a9288381c0a8289381c0a828a381c0a828ab81c0a828b381c0a928c381c0a928cb81c0aa28d381c0ab28db81c0ac28db81c0ad28db81c0af28e381c0af2a5cc23ce0702c0ea3349a49a4d188c381c0b15ab46e36e0702c4eb51d8eb81c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c64 : Segment b7 64 128 4159 :=
  Segment.checked (readColumns 64 0x1b2ce16f3205c0c3171381c0bf272381c0bc272b81c0b8272b81c0b6273381c0b3273381c0b1273381c0ae273381c0ac273381c0aa273381c0a8273381c0a6272b81c0a4272b81c0a2272381c0a0271b81c09f271381c09d2702705be9b16f2685b89916ca605ae9716a2585a095165a5458a9415fa5057293175b81c0dd57a54df4e070361489a382381c0d4286381c0d128a381c0ce28db81c0cb290b81c0c8293b81c0c4296381c0c0299381c0bc29b381c0b829db81c0b529fb81c0b22a2381c0af2a3b81c0ad2a5b81c0ab2a7b81c0aa2a9381c0a92ab381c0a82acb81c0a82ae381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 192 3607 :=
  Segment.checked (readColumns 64 0x27f2779381c0b13a0c85dee0702e4e871a75b81c0c33a2449cce070340e8b0a1a2c1068afe1a2be4688f51a1bc4686ee1a13ac682e81a039867ee419fb8867ae019e380676e070378a74e070370a72e07036ca6ee070368a6ce070368a68e070364a66e070360a62e070360a5ee07035ca5ae07035ca58e07035ca54e070358a50e070358a4ae07035ca46e07035ca40e07035ca3ce070360a36e070360a32e070364a2ce070364a28e070368a22e07036ca1ce07036ca18e070370a12e070374a0ce070374a06e070378a00e017eb805f4e017bb805e8e0177b904001c0de1000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c192 : Segment b7 192 256 11232 :=
  Segment.checked (readColumns 64 0x87381c0a150988e1ae070281405f386381c09e4f16ce18e0702f97c9c4e161216e0702f97c9b4d959214e0702f57a9a4d14d212e0702f178984c141210e0702f178974b93920ce0702ed76964b13120ae0702ed76954a925206e07030d7647380381c0c95d918dfce070339784437d381c0d25f108dece0703598241378381c0db620fcdcee0650f89a43d16e0f05c4e0700ec9cce0700ec9d2e0700e89dae0700e89e0e0700e49e6e0700e49eee0700e49f4e0700e89fae0700e8a00e0700e8a04e0700eca0ae0700f0a10e0700f0a14e0700f4a18e0700fca1ee070100a22e070104a26e07010ca2ae070114a2ee070118a32e070120a36e070128a3ae070134a3ee07013ca40e070148a40e070150a40e07015ca40e070168a40e070174a3ee070184a3ce070190a3ae0701a0a36e0701aca32e0701bca2ce0701cca24e0701e0a1ee0701f0a16e070204a10e070218a08e07022ca02e0702409fce0702589f6e0702709f0e07028ca73307ab81c0a93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join (Segment.join b7c0 b7c64 (by decide) (by decide)) (Segment.join b7c128 b7c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b8 : Box := ⟨168,176,304,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 64 8950 :=
  Segment.checked (readColumns 64 0xafb81c0a42b1381c0a52b2381c0a62b3b81c0a72b4b81c0a82b5b81c0aa2b6b81c0ac2b7b81c0af2b8381c0b12b9381c0b32b9b81c0b62ba381c0b82bab81c0bb2bb381c0be2bbb81c0c02bbb81c0c32bc381c0c62bc381c0c92bc381c0cc2bc381c0ce2bc381c0d12bc381c0d42bbb81c0d82bbb81c0db2bb381c0de2bab886eae71b9bb46e4f41b8bec6df037036cadb0b74381c0ce3b5c45d8e070318ed31777b81c0c03b3471e4e0702f0ec7217ab81c0b83b0499f0e0702d0eb92b7d381c0b13ac4c5fae0702bcea5377fb81c0ac380b81c0aa281b81c0a9282b81c0a7283b81c0a6284381c0a5285381c0a5286381c0a4286b81c0a4287381c0a3288381c0a3288b81c0a3289381c0a4289b81c0a528a381c0a628ab81c0a628b381c0a728b381c0a928b381c0ab28b381c0ac28b381c0ae28b381c0af28ab81c0b12a6cce2ae0702c8ea72c8a381c0b33) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c64 : Segment b8 64 128 3582 :=
  Segment.checked (readColumns 64 0x1a8c516c3005b4bb16dae05b8b516eac85bcaf16f2b05bcaa16f2a05baa616ea905b8a316d2845b2a016ba785aa9d169a705a09b16626858e991612645789815b2605d6e070375589a37d381c0d8282381c0d5286381c0d228a381c0cf28d381c0cc290b81c0c8293381c0c5296381c0c2298b81c0be29b381c0ba29db81c0b629fb81c0b12a2381c0ad2a4381c0a92a6381c0a72a7b81c0a62a9b81c0a52ab381c0a42acb81c0a42ae381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 192 4137 :=
  Segment.checked (readColumns 64 0xa1491e4e0702c0e891e77b81c0b93a3461d6e07030ce8f1173381c0d03a4424691021a43f0690f71a3bc868eee1a33ac68ce81a2b94688e21a2380686e070378a84e070374a82e07036ca80e070368a7ee070360a7ae07035ca78e070358a76e070354a72e070350a70e07034ca6ce070348a6ae070344a66e070344a62e070340a5ee070340a5ae070340a56e070340a52e070340a4ce070340a48e070344a42e070344a3ee070348a38e070348a34e07034ca2ee070350a28e070354a24e070358a1ee07035ca18e070360a12e070364a0ce070368a06e07036ca00e0703709fae0703749f4e0703789ece01793805dce0174b805c8e01000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c192 : Segment b8 192 256 10785 :=
  Segment.checked (readColumns 64 0x218e0702b13268385381c0ae4e990e12e0702c14261384381c0b252174e0ee0702d54e5a383381c0b75515ce0ae0702e95855382381c0be57148e06e0703056050380b81c0c559134e00e0703216a4b37f381c0cc5b924df6e070341724737c381c0d35e114de8e07035d7e44377b81c0db61908dcee0649049a24016d0fc5c03e172381c03d274381c03d275b81c03c277381c03c278b81c03c27a381c03c27bb81c03c27d381c03c27eb81c03c27fb81c03d281381c03d282381c03e283b81c03f284b81c040285b81c041286b81c043288381c044289381c04628a381c04728ab81c04928bb81c04b28cb81c04d28db81c05028e381c05228e381c05528e381c05828e381c05b28e381c05e28db81c06128db81c06528cb81c06828c381c06c28b381c07028a381c074289381c078287b81c07c286381c081284b81c085283381c08b281381c09027fb81c09627e381c09c29cccdf2e070288e7f2a7b381c0a93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join (Segment.join b8c0 b8c64 (by decide) (by decide)) (Segment.join b8c128 b8c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨160,176,256,320,81920,90112⟩ := (cutB 288 (cutA 168 (cutB 272 b0_ok b1_ok) (cutB 272 b2_ok b3_ok)) (cutA 168 (cutF 86016 b4_ok b5_ok) (cutF 86016 b6_ok (cutB 304 b7_ok b8_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
