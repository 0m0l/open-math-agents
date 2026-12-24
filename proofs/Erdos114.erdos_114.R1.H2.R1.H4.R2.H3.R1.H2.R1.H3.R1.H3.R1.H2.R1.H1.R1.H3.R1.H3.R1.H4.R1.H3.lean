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
def b0 : Box := ⟨160,168,256,272,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13684 :=
  Segment.checked (readColumns 128 0x1d8e0703549dae0703489dce07033c9dee0703309e0e0703249e0e0703189e2e0703109e4e0703049e4e0702f89e6e0702f09e6e0702e49e6e0702dc9e8e0702d09e8e0702c89e8e0702c09e8e0702b49e8e0702ac9e6e0702a49e6e07029c9e4e0702989e2e0702909e0e0702889e0e0702849dee07027c9dae0702789d8e0702709d6e07026c9d4e0702689d0e0702649cce0702609cae07025c9c6e0702589c09616fa545b89516ca505aa94168a505989416325057e9415ca505cce058a549f0e070361489b381b81c0d5286381c0d1289b81c0ce28d381c0cc290381c0c9293381c0c6295b81c0c4298b81c0c129ab81c0bf29d381c0bd29f381c0bb2a1381c0b92a3381c0b82a5381c0b72a6b81c0b62a8b81c0b52aa381c0b52abb81c0b42ad381c0b42aeb81c0b52afb81c0b52b1381c0b62b2381c0b62b3381c0b72b4381c0b92b5381c0bb2b5b81c0bd2b6381c0bf2b6b81c0c12b7381c0c32b7b81c0c52b8381c0c72b8381c0ca2b8b81c0cc2b8b81c0ce2b8b81c0d12b8b81c0d32b8b81c0d62b8381c0d82b8381c0db2b7b81c0de2b73806dae51b63a46d4ee1b4bcc6cef91b2bfc6c7051b04306bb1575381c0d13acc75dce070328eab2579381c0c53a7cb5eae070304e873c7c381c0be37db81c0bc27f381c0ba280381c0b8281b81c0b6283381c0b5284381c0b4285b81c0b3287381c0b2288381c0b1289b81c0b028ab81c0af28bb81c0af28d381c0ae28e381c0ae28fb81c0ae290b81c0ad292b81c0ad294b81c0ad299381c0ac2a144622e0702b0e97158ab81c0ab3a8c6230e0702aceab1a8d381c0ab3ad4763ae0702acebd1f8fb81c0aa3b0c8240e0702a8ecb2291381c0aa3b449248e0702a4ed72592b81c0a93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13493 :=
  Segment.checked (readColumns 128 0x8b381c0994c948e2ce070261304f38ab81c0974b934e28e0702552a4a389b81c0944a120e22e07024d2646388381c0924910ce1ce0702452241386381c0b85c241203f484b81c0b85c23d1e3e483381c0b75ba391c3c481381c0cc662dd6e8d468e95fce07032d8a3937cb81c0d3620e0de6e0703658c37375381c0de650d4da23516e0d05c6e0700cc9cee0700cc9d6e0700cc9dee0700c89e6e0700c89eee0700c89f4e0700cc9fce0700cca02e0700d0a08e0700d0a0ee0700d4a14e0700d8a1ae0700dca1ee0700e0a24e0700e4a28e0700eca2ee0700f0a32e0700f8a36e070100a3ae070108a3ee070110a42e070118a44e070124a48e07012ca4ae070138a4ae070144a46e070150a42e07015ca3ee070168a3ae070178a34e070188a2ee070198a2ae0701a8a24e0701b8a1ee0701c8a18e0701dca14e0701eca0ee070200a08e070214a04e0702289fee0702409fae0702549f6e07026c9f0e0702889ece0702a09e6e0702c09e0e0702e09dae070304a6d2074381c0cd39cc586731019cc2c6710719bc0c66d0019abf4668fb199be4664f7198bd465ef41973cc65af2195bc4654f11943c064cf01923bc644ef1903bc63cef18e3c0634f018c3c062af11893c861ef31863d460ef7180bec400000000001accb16eb1c5c0c61703185c0c81703285c0cd1703445c0d610000000073b81c0dd275381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨160,168,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13419 :=
  Segment.checked (readColumns 128 0x72381c0db273381c0d7274381c0d3274b81c0d0275381c0cd275b81c0ca276381c0c7276b81c0c5276b81c0c2277381c0bf277381c0bd277b81c0ba277b81c0b8277b81c0b6277b81c0b3277b81c0b1277b81c0af277b81c0ad277381c0ab277381c0a9276b81c0a8276381c0a6275b81c0a4275381c0a3274b81c0a1274381c0a0273b81c09f273381c09e272381c09d271b81c09c27026c5be9a16ea685b49916c2645a899168a6059a98163a605829915d2645669a173381529e27cb81c0d8282381c0d4286381c0d128a381c0ce28db81c0cc290b81c0c9293b81c0c7296b81c0c4299381c0c229bb81c0c029db81c0be2a0381c0bd2a2381c0bb2a4381c0ba2a5b81c0b92a7b81c0b82a9381c0b72ab381c0b72acb81c0b62ae381c0b62af381c0b62b0b81c0b72b1b81c0b72b3381c0b82b4381c0b92b5381c0bb2b5b81c0bc2b6b81c0be2b7381c0c02b7b81c0c22b8381c0c42b8b81c0c62b9381c0c82b9381c0ca2b9b81c0cd2b9b81c0cf2b9b81c0d12b9b81c0d42b9b81c0d62b9381c0d92b9381c0dc2b8b81c0de2b83886dee61b73ac6d8f01b5bd46d2fa1b3c006cb061b14346bf1675381c0d03adc79dee070324eaf2679b81c0c43a8cbdece070304e8b3d7cb81c0bd37e381c0bb27fb81c0b9281381c0b7282b81c0b5283b81c0b4285381c0b2286b81c0b1287b81c0b0289381c0af28a381c0ae28bb81c0ae28cb81c0ad28db81c0ac28f381c0ac290381c0ac291b81c0ab293381c0ab295b81c0ab299b81c0aa2a1c4622e0702a8e9b168b381c0aa3a946632e0702a8eaf1b8db81c0aa3ae47a3ce0702a8ec12090381c0a93b1c8642e0702a4ecf2391b81c0a93b54964ae0702a4edb2693381c0a93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13270 :=
  Segment.checked (readColumns 128 0x8bb81c0984c140e2ce07025d2e4d38ab81c0964b12ce28e0702512848389b81c09349918e22e0702492443388381c09148904e1ce0702e17090480fd218e0702e1708f478f5212e0702dd6e8e470ed20ce0702dd6e8d468e9204e07032d96b65b231183857f381c0cc610dcdf2e07034d8635379b81c0d9628d0dd4e07037992333688c85b632171b81c031273b81c031275b81c030277b81c030279b81c03027b381c03027d381c03027eb81c031280381c031281b81c032283381c033284b81c034286381c035287381c036288b81c037289b81c03928ab81c03a28bb81c03c28cb81c03e28db81c04028eb81c04228fb81c044290381c047291381c049291381c04c291381c04f290381c05228f381c05528e381c05928d381c05c28c381c06028ab81c064289b81c068288381c06c287381c070285b81c075284b81c07a283381c07f282381c084281381c089280381c08f27eb81c09427db81c09a27cb81c0a127bb81c0a727a381c0af278b81c0b7277381c0c0274381c0cc29a47066b1519ac406690c19a42466705199408663001983f865efc1973ec65af9195be0654f71943d864ef6192bd4648f51913d0640f418f3d0638f418d3d0630f418abd4626f51883d8618f81843e840000000000001acca16eb185c0c51703185c0c71703285c0cd1703445c0d610000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨160,168,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13268 :=
  Segment.checked (readColumns 128 0x703485c6e0703349cae0703289cee0703189d0e07030c9d2e0703009d4e0702f49d6e0702e89d6e0702dc9d8e0702d49d8e0702c89d8e0702c09d8e0702b89d8e0702b09d6e0702a89d6e0702a09d4e0702989d4e0702949d2e07028c9d0e0702849cee0702809cce0702789cae0702749c6e0702709c4e07026c9c09a16f2645b89816d2605ae9716a25c5a096165a5858a9615f258570961733815e9727c381c0d8281b81c0d5286381c0d128a381c0ce28d381c0cb290b81c0c8293b81c0c5296381c0c3298b81c0c029b381c0bd29d381c0bb29fb81c0b82a1b81c0b62a3b81c0b52a5b81c0b32a7381c0b22a9381c0b12aab81c0b02ac381c0b02adb81c0b02af381c0b02b0b81c0b02b1b81c0b12b2b81c0b22b4381c0b32b4b81c0b52b5b81c0b62b6b81c0b82b7381c0bb2b7b81c0bd2b8381c0bf2b8b81c0c12b9381c0c42b9b81c0c62b9b81c0c82b9b81c0cb2ba381c0cd2ba381c0d02ba381c0d32b9b81c0d52b9b81c0d82b9381c0db2b9381c0de2b8b846e0e51b7ba86daef1b63d46d4fb1b44046cd081b1c45d2e070340ec11876b81c0c93aec7de2e070310eb3267a381c0bf3a9cb9eee0702f0e99387cb81c0b937e381c0b727fb81c0b5280b81c0b3281b81c0b2283381c0b1284381c0af285381c0ae286b81c0ad287b81c0ad288b81c0ac28a381c0ab28b381c0ab28c381c0ab28d381c0ab28e381c0ab28eb81c0ab28fb81c0ac291381c0ac293381c0ac298381c0ac2a3c4e26e0702b4e9d178bb81c0ad3aa46a34e0702b4eb11c8e381c0ad3aec7a3ce0702b8ec12090381c0ae3b248a44e0702b8ecf2391b81c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 14181 :=
  Segment.checked (readColumns 128 0x89381c09b4d958e22e0702693453388b81c0984c140e20e07025d2e4e387b81c0964b12ce1ce0702ed76954a925218e0702e974944a11d216e0702e5729249111212e0702e572914890920ce0702e1709048101208e0702e17090480fd200e07033198c763b0984b85c23d1e3d77eb81c0ce608f0df0e070351843a379381c0d9628e4dd2e07037992383688dc5b636171381c035273381c035275381c034277381c034279381c03427ab81c03427cb81c03427e381c03427fb81c035281381c035282b81c036284381c037285381c038286b81c039287b81c03a289381c03c28a381c03d28b381c03f28c381c04128d381c04328e381c04528f381c04728fb81c049290b81c04c291381c04e291381c051291381c054291381c057290b81c05a290381c05e28eb81c06128d381c06528c381c06928ab81c06d288b81c071287b81c076286381c07a284b81c07f283381c084281b81c08a280381c08f27f381c09527db81c09b27cb81c0a127b381c0a8279b81c0af278381c0b729d491dae070304e7b1a74381c0cd39fc4867f0b19fc1867f0219f3f867afa19e3dc676f419dbc8674f019cbb8670ec19b3ac66ae919a3a0666e7198b98660e519739465ae4195b8c652e3193b8c64ce2192388644e218fb8863ae218db8c630e318ab90626e418839461ce6185b98610e7182ba0604e917fba85f8eb17c3b0400001bace1703385c0d017034c5c0d810000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨160,168,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12961 :=
  Segment.checked (readColumns 128 0x1b2d516fb385c0ca171381c0c6272381c0c2272b81c0bf272b81c0bc273381c0ba273b81c0b7273b81c0b5273b81c0b2273b81c0b0273381c0ae273381c0ac272b81c0ab272b81c0a9272381c0a7272381c0a5271b81c0a4271381c0a22702845bea016f27c5b89e16d2785b09d16aa705a49c167a6c5949b162a6c57e9b15c2705649c1733805f2e070360a08e070350a18e070344a28e070338a36e07032ca44e070324a50e070318a5ae07030ca64e070304a6ee0702fca78e0702f0a80e0702e8a88e0702e0a90e0702dca98e0702d4aa0e0702d0aa6e0702ccaaee0702ccab4e0702c8abae0702c8ac0e0702c8ac4e0702c8acae0702ccacee0702d0ad2e0702d0ad6e0702d8adae0702e0adee0702e8ae0e0702f0ae2e0702f8ae4e070300ae6e070308ae8e070314aeae07031caeae070324aeae070330aece070338aece070344aeae07034caeae070358aeae070364ae8e070370ae6e01b9b886e4e71b83ac6def11b6bd86d8fc1b54086d10a1b2c49d2e070340ec51a77381c0c83af485e4e07030ceb5287ab81c0bf3aacc1f0e0702ece9b3a7db81c0b937eb81c0b6280381c0b4281381c0b2282b81c0b1283b81c0af285381c0ae286381c0ad287381c0ac288b81c0ab289b81c0aa28ab81c0aa28c381c0a928d381c0a928e381c0a928eb81c0a928fb81c0aa290b81c0aa292381c0aa294381c0aa298381c0ab2a4c5228e0702acea1188c381c0ac3ab46e36e0702b0eb51d8eb81c0ac3afc7e3ee0702b4ec52190b81c0ad3b348e46e0702b4ed32492381c0ad3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 14031 :=
  Segment.checked (readColumns 128 0x224e0702693454389381c0994c944e22e07025d2e4e388381c0964b12ce1ee0702552a49387381c0ba5d24d2646486381c0b95ca492444485b81c0b95ca452242484b81c0b85c2412040483381c0b85c23d1e3e482381c0cc662dd6e8e470f1602e070321803b37eb81c0cf600e4df0e0703518238379381c0d9620dcdd4e07037992353688d05b634171381c033273381c032275381c032277381c032278b81c03227ab81c03227c381c03227db81c03227f381c033280b81c033282381c034283b81c035284b81c036286381c037287381c038288381c03a289381c03b28a381c03d28b381c03f28c381c04028d381c04328e381c04528eb81c04728fb81c04a290381c04c290381c04f28fb81c05228fb81c05528f381c05828eb81c05c28d381c06028c381c06328ab81c067289b81c06b288381c070286b81c074285b81c079284381c07e283381c083281b81c088280b81c08e27f381c09427e381c09a27cb81c0a027bb81c0a727a381c0ae278b81c0b6277381c0c029cc81d0e070330e791619e4406790b19e4186770219dbf8674fb19cbe4670f619bbd066cf219abc0668ef199bb8664ec198bac65eea1973a465ae8195ba0652e719439864ce6192398646e5190b9463ee518e394634e618bb9862ae618939c620e7186b9c616e81843a460ae91813a85feeb17e3ac5f2ed100006ab405bacd1703385c0d017034c5c0d810000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨168,176,256,272,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13593 :=
  Segment.checked (readColumns 128 0x1cee0703649d2e0703549d4e0703489d6e07033c9d8e0703309dae0703249dce0703189dee07030c9dee0703049e0e0702f89e0e0702f09e2e0702e49e2e0702dc9e4e0702d09e4e0702c89e4e0702bc9e4e0702b49e4e0702ac9e2e0702a49e2e07029c9e0e0702949e0e0702909dee0702889dce0702809dae07027c9d8e0702749d6e0702709d4e07026c9d0e0702689cee0702649cae0702609c6e07025c9c4e0702589c09516ea545b49416ba505a89416824c5949316224c57a9315ba4c5d8e0703755c9537db81c0d7282b81c0d4287381c0d128ab81c0ce28e381c0cb291381c0c8294381c0c5296b81c0c3299381c0c029bb81c0be29db81c0bc2a0381c0ba2a2381c0b82a4381c0b72a5b81c0b62a7b81c0b52a9381c0b42aab81c0b32acb81c0b32adb81c0b32af381c0b32b0b81c0b42b1b81c0b42b2b81c0b52b4381c0b62b4b81c0b82b5b81c0ba2b6b81c0bc2b7381c0be2b7b81c0c02b8381c0c22b8b81c0c42b8b81c0c62b9381c0c92b9381c0cb2b9b81c0cd2b9b81c0d02b9b81c0d22b9381c0d52b9381c0d72b9381c0da2b8b81c0dd2b83806dee31b73a06daed1b5bc86d2f81b43f86cd041b1c2dc4e07036cec11475381c0cf3aec6ddce070324eb32379381c0c43aa4a9eae070304e9b347c381c0be37db81c0bb27eb81c0b9280381c0b7281b81c0b6282b81c0b4284381c0b3285381c0b2286b81c0b1287b81c0b0289381c0af28a381c0af28b381c0ae28c381c0ad28db81c0ad28eb81c0ad28fb81c0ac291381c0ac292b81c0ac295381c0ab29cb81c0ab2a3c4e26e0702ace9d178bb81c0ab3a9c6632e0702aceb11c8e381c0aa3ae47a3ce0702a8ec12090381c0aa3b1c8642e0702a8ecd2391b81c0aa3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13587 :=
  Segment.checked (readColumns 128 0x8b381c09b4d958e2ce070269345438ab81c0994c944e28e07025d2e4e389b81c0964b130e24e0702552a49388b81c0944a11ce1ee0702e974934991521ae0702e572924910d216e0702e5729148905210e0702e17090480fd20ae0702e1708f478f5202e07033198c2612dd6e8e470f19fae07033d823a37c381c0d5610e4de2e0703698a38373b8194362698d85ba35171b81c034273b81c034275b81c034277b81c033279b81c03327b381c03327d381c03427eb81c034280381c034281b81c035283381c036284b81c037286381c038287381c039288b81c03a289b81c03c28b381c03d28c381c03f28d381c04128e381c04328f381c045290381c047290b81c049291b81c04c292381c04f292381c052291b81c055290b81c05828fb81c05b28eb81c05f28d381c06228bb81c06628ab81c06a289381c06e287b81c073286381c077284b81c07c283b81c081282381c086280b81c08b27fb81c09127e381c09627d381c09c27c381c0a327ab81c0aa279b81c0b1278381c0b9276381c0c329b475cce070340e731419cc386730919c41466f0119b3f866afb19a3e4666f71993d4662f41983c865cf1196bc0656ef1953bc650ee1933b864aed191bb4642ed18fbb463aed18dbb4630ee18b3b8626ef1883c061af1184bcc60af517fbe4400000000001aece16f3285c0ca1703285c0cc17033c5c0d3170360400000001c4e01) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨168,176,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13297 :=
  Segment.checked (readColumns 128 0x1c6e07035c9cae07034c9cee0703409d0e0703349d2e0703289d4e07031c9d4e0703109d6e0703089d8e0702fc9d8e0702f49dae0702e89dae0702e09dae0702d49dae0702cc9dce0702c49dae0702b89dae0702b09d8e0702ac9d8e0702a49d6e07029c9d4e0702989d4e0702909d2e07028c9d0e0702849cee0702809cce0702789c8e0702749c6e0702709c09b17026c5ba9a16da645b29916b2605a698167a6059698162a6057e9815c26456299176381c0dd27db81c0d7283381c0d3287381c0d028b381c0cd28eb81c0cb291b81c0c8294b81c0c6297381c0c4299b81c0c129c381c0bf29eb81c0bd2a0b81c0bc2a2b81c0ba2a4b81c0b92a6b81c0b82a8381c0b72aa381c0b62abb81c0b52ad381c0b52aeb81c0b52b0381c0b52b1381c0b62b2b81c0b62b3b81c0b72b4b81c0b82b5b81c0b92b6b81c0bb2b7381c0bd2b8381c0bf2b8b81c0c12b9381c0c32b9b81c0c52b9b81c0c72ba381c0c92ba381c0cc2bab81c0ce2bab81c0d12bab81c0d32ba381c0d62ba381c0d82ba381c0db2b9b81c0de2b93806e2e51b83a46deee1b6bcc6d6f91b53fc6cf051b2c35c4e07036cec51575b81c0cf3af475dee070320eb52479b81c0c33ab4b1ece070300e9f357cb81c0bd37e381c0ba27fb81c0b8280b81c0b6282381c0b5283b81c0b3284b81c0b2286381c0b0287381c0af288b81c0ae289b81c0ae28b381c0ad28c381c0ac28d381c0ac28e381c0ab28fb81c0ab290b81c0ab291b81c0aa293381c0aa295b81c0aa29cb81c0aa2a445228e0702a8e9f178bb81c0aa3aac6a34e0702a4eb51d8eb81c0a93af47e3ee0702a4ec52190b81c0a93b2c8a44e0702a4ed32492381c0a93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13381 :=
  Segment.checked (readColumns 128 0x8bb81c09a4d150e2ce070265325138ab81c0984c13ce28e0702592c4c389b81c0954a924e24e0702512847388b81c0ba5d24d2645487b81c0b95ca452242486b81c0b85c2412040485b81c0b85c23d1e3e484381c0b85c23d1e3d482b81c0cc662dd6e8e470ed602e070321803937eb81c0cf600e0df0e0703558236378b81c0da620d4dcee0650d09a43316e8cc5c6e0700c89cee0700c89d6e0700c49dee0700c49e4e0700c49ece0700c49f2e0700c49f8e0700c8a00e0700c8a06e0700cca0ae0700cca10e0700d0a16e0700d4a1ae0700dca20e0700e0a24e0700e4a28e0700eca2ce0700f4a30e0700fca34e070104a38e07010ca3ce070114a3ee07011ca42e070128a42e070134a42e070140a40e07014ca3ce070158a38e070164a34e070174a30e070184a2ae070194a26e0701a4a20e0701b4a1ce0701c4a16e0701d8a12e0701e8a0ce0701fca08e070214a02e0702289fee07023c9fae0702549f6e07026c9f0e0702889ece0702a49e6e0702c09e0e0702e49dae070308a5b2873b81c0d039a46466b1319ac3c6690a19a41c66703199404662fe1983f065efa1973e465af7195bd8654f51943d064ef3192bcc648f21913c8640f218f3c8638f218d3c8630f218b3c8628f3188bcc61cf51853d860cf8100000000000006bb345bcc91703245c0ca1703305c0cf17034c5c0d81000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨168,176,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13125 :=
  Segment.checked (readColumns 128 0x1b8d517033c5c4e07032c9c8e07031c9cae0703109cce0703009cee0702f49d0e0702e89d2e0702e09d4e0702d49d4e0702c89d4e0702c09d4e0702b89d4e0702b09d2e0702a89d2e0702a09d0e0702989d0e0702949cee07028c9cce0702849cce0702809cae0702789c6e0702749c4e0702709c09b16fa685ba9916da605b09816aa5c5a496167258590961612585789515b2545d8e070375589837db81c0d8282b81c0d4286b81c0d128ab81c0ce28e381c0ca291381c0c7294381c0c5296b81c0c2299381c0bf29bb81c0bc29e381c0ba2a0381c0b72a2381c0b52a4381c0b32a6381c0b22a8381c0b12a9b81c0b02ab381c0af2ad381c0af2ae381c0af2afb81c0af2b1381c0af2b2381c0b02b3b81c0b12b4b81c0b22b5b81c0b32b6b81c0b52b7381c0b72b8381c0ba2b8b81c0bc2b9381c0be2b9b81c0c02ba381c0c32ba381c0c52bab81c0c72bab81c0ca2bab81c0cc2bab81c0cf2bab81c0d22bab81c0d42bab81c0d72ba381c0da2ba381c0dd2b9b806e4e41b8ba46deee1b73d06d8fa1b54006d10871381c0db3b3441d2e070338ec71877381c0c83b0479e2e07030ceb9257a381c0bf3ac4adeee0702ecea5337cb81c0b93a3505f8e0702d8dfce0702d0a02e0702cca06e0702c4a0ae0702c0a10e0702bca14e0702b8a18e0702b4a1ce0702b0a22e0702aca26e0702aca2ae0702a8a2ee0702a8a32e0702a8a34e0702a8a38e0702a8a3ae0702aca3ee0702aca44e0702aca4ae0702b0a54e0702b0a952f97c562ae0702b52a3188c381c0ad3ab46e36e0702b4eb51d8eb81c0ad3af47e3ee0702b8ec52190b81c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 14286 :=
  Segment.checked (readColumns 128 0x89381c09e4f16ce22e0702713858388b81c09b4d954e20e0702653252387b81c0984c13ce1ce0702f178974b93521ae0702ed76954a929218e0702e974944a121214e0702e9749349919210e0702e572924911120ce0703359ab95ca452242581b81c0c260900e00e07032d7c3e37e381c0d15f8f4deee070359823b378b81c0da628e8dcee0650e49a43816e0dc5c4e0700d89cce0700d89d4e0700d49dce0700d49e2e0700d49eae0700d49f0e0700d49f6e0700d49fce0700d8a02e0700d8a08e0700dca0ee0700e0a12e0700e4a18e0700e8a1ce0700eca22e0700f4a26e0700f8a2ae070100a2ee070104a32e07010ca36e070114a3ae070120a3ce070128a40e070130a42e07013ca42e070148a42e070154a42e070160a40e07016ca3ee070178a3ae070188a34e070198a2ee0701a8a28e0701b8a22e0701c8a1ce0701dca16e0701eca10e070200a0ce070214a06e070228a00e0702409fae0702589f6e0702709f0e0702889eae0702a49e6e0702c0a692d78381c0b939dc85d8e07030ce7b1873381c0d039fc4067f0a19fc1467d0019ebf067af819e3d4676f319d3c0672ee19c3b066eeb19b3a466ae819a39c664e6198b9465ee419738c658e2195b88652e1193b8464ae0191b80644e018fb8063ae018d384630e118ab88626e218838c61ce3185b90610e5182b94606e618039c5fae817cba45ecea1000006eb485c0d31703585c0da1000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨168,176,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12818 :=
  Segment.checked (readColumns 128 0x1b2d116eb2c5c0c717030c5c4e0703009c6e0702f49c8e0702e89c8e0702dc9cae0702d49cae0702cc9c8e0702c49c8e0702b89c8e0702b49c8e0702ac9c6e0702a49c6e07029c9c4e0702949c0a41702885bea116ea805b89f16d2785b09d16b2745a69c16827059a9b16426c5869b15e26c56c9c157a705d8e0703749f6e07035ca0ae07034ca1ce070340a2ce070334a3ae070328a46e070320a52e070314a5ce07030ca68e070300a70e0702f8a7ae0702eca84e0702e4a8ce0702dca94e0702d8a9ce0702d0aa2e0702ccaaae0702c8ab0e0702c4ab6e0702c4abce0702c4ac2e0702c4ac8e0702c4acce0702c8ad0e0702c8ad6e0702ccadae0702d4adce0702dcae0e0702e4ae2e0702ecae6e0702f4ae8e0702fcaeae070304aeae070310aece070318aeee070320aeee07032caeee070334aeee070340aeee07034caeee070354aeee070360aece07036caeae070378aeae11ba3986e4ea1b8bc06e0f51b73f06d9021b5429c4e07036ced11275381c0ce3b2c65dce07031cec32079381c0c23af499eae0702f8eb32d7c381c0bb3a9cd5f4e0702e0dfae0702d4a00e0702cca04e0702c8a0ae0702c0a0ee0702bca12e0702b4a18e0702b0a1ce0702aca20e0702a8a24e0702a8a2ae0702a4a2ee0702a0a32e0702a0a36e0702a0a38e0702a0a3ce0702a0a3ee0702a4a42e0702a4a46e0702a8a4ce0702a8a54e0702aca993198c5a2ce0702ad2a7198cb81c0ac3ac47238e0702b0ebb1e8f381c0ac3b0c8240e0702b4ec92291381c0ad3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14128 :=
  Segment.checked (readColumns 128 0x89b81c09c4e160e24e07026d3655388b81c0994c948e20e0702613050387b81c0bc5e25d2e4d487381c0bb5da552a4a486b81c0ba5d2512848486381c0ba5d24d2646485381c0b95ca492443484381c0b95ca452241483381c0cc662e17090480fd606e070315783e380381c0cb5e0f0df8e0703457c3a37bb81c0d6600e4de2e0703698838373b8192362690d45b835171381c034273381c033275381c033276b81c033278b81c03327a381c03327bb81c03327d381c03327eb81c033280381c034281b81c035283381c036284381c037285b81c038286b81c039287b81c03a288b81c03c289b81c03e28ab81c03f28bb81c04128cb81c04328db81c04628e381c04828f381c04a28f381c04d28f381c05028f381c05328f381c05628eb81c05928e381c05d28d381c06028c381c06428ab81c068289381c06c288381c071286b81c075285381c07a284381c07f282b81c084281b81c089280381c08f27f381c09527db81c09b27cb81c0a127b381c0a8279b81c0b0278381c0b8299ca9dae070308e731d73b81c0d039dc506790e19e4246770419dc00674fd19cbe8672f719c3d466ef319b3c466aef19a3b4666ec1993ac660ea197ba065ce819639c656e6194b94650e5193390648e4191390640e318f38c638e318d39062ee418ab90624e518839461ae5185b98610e6182b9c606e81803a05fae917d3a85eceb1000006eb445c0d21703545c0d91000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨160,168,288,304,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12826 :=
  Segment.checked (readColumns 128 0x1b2cb16eb185c0c11702f45c4e0702e89c4e0702e09c6e0702d49c6e0702cc9c6e0702c09c6e0702b89c6e0702b09c6e0702a89c6e0702a09c4e0702989c4e0702909c0a31702845bca016ea7c5b69e16ca745ae9c16a26c5a29b166a68590991612645789915b2645cce056a6c9f0e070364a06e070354a18e070348a26e07033ca34e070330a42e070320a4ee070314a58e070308a62e0702f8a6ce0702eca76e0702e4a7ee0702d8a88e0702cca90e0702c4a96e0702bca9ee0702b8aa6e0702b4aace0702b0ab2e0702b0ab8e0702b0abee0702b0ac4e0702b0ac8e0702b4acce0702b8ad2e0702bcad6e0702c0adae0702c8adce0702d4ae0e0702dcae2e0702e4ae4e0702ecae6e0702f8ae8e070300aeae07030caeae070314aece070320aece070328aece070334aece070340aece07034caece070354aeae070360aeae07036cae8e070378ae6e21b939c6e2ec1b83c46dcf81b6bf86d7061b4439d0e070340ecd1576b81c0c83b1c71e0e070308ec12279b81c0be3ae4a1ece0702e8eaf2f7cb81c0b73a8cd9f6e0702d0dfae0702c8a00e0702c0a04e0702b8a08e0702b4a0ce0702b0a10e0702aca14e0702a8a18e0702a4a1ce0702a0a20e0702a0a24e07029ca28e07029ca2ce07029ca30e07029ca32e0702a0a34e0702a4a38e0702a4a3ae0702a8a3ce0702aca3ee0702b4a42e0702b8a953092b81c0ae3a8cd269188c381c0af4abc6e36e0702c0eb71d8eb81c0b03afc7e3ee0702c4ec72190b81c0b13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14665 :=
  Segment.checked (readColumns 128 0x21ce0702753a5a386b81c09c4e15ce1ae0702693454386381c0bd5ea653251485b81c0bc5e261304f485381c0bb5da592c4c484b81c0bb5da552a4a483b81c0ba5d2512848483381c0ba5d24d2646482381c0cd66ae5729249111602e0703157c4237f381c0cb5e900df6e0703417e3e37bb81c0d5608f4de2e070369883c374b81c0de648e8da23916d0e05c4e0700e09cae0700dc9d2e0700d89dae0700d89e0e0700d89e6e0700d89eee0700d89f4e0700d89fae0700d89fee0700dca04e0700e0a0ae0700e0a0ee0700e4a14e0700e8a18e0700eca1ee0700f4a22e0700f8a26e070100a2ae070108a2ee07010ca32e070114a34e07011ca38e070128a3ce070130a3ee07013ca3ee070144a3ee070150a3ee07015ca3ce07016ca3ce070178a3ae070184a36e070194a34e0701a4a2ee0701b4a28e0701c4a22e0701d4a1ce0701e8a14e0701fca0ee070210a08e070224a04e0702389fee0702509f8e0702689f2e0702809ece07029c9e6e0702bca7b2778381c0b73a047ddae070300e851774381c0cd3a243c689091a240c686fe1a1be8684f61a13cc682f01a03b467eeb19f3a467ae719e394676e319d388672e019c38066ce070378a6ae070374a68e070374a64e070370a60e07036ca5ee07036ca5ae07036ca56e070368a54e070368a4ee070368a4ae070368a46e070368a40e070368a3ce07036ca38e07036ca32e07036ca2ee070370a28e070370a22e070374a1ee070374a18e070378a12e070378a0ee0182380602e017f3805f6e017c3845e8e41000703785c0db10000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨160,168,304,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 12381 :=
  Segment.checked (readColumns 128 0x1a0c616a3005aebb16c2e05b2b516d2c85b4af16d2b45b4ab16caa45b0a716ba985aca416a28c5a4a216828459aa0164a7c5889f15f2785709e1592785cce017c381c0d9281381c0d5285b81c0d2289b81c0cf28d381c0cc290381c0c9293381c0c6296381c0c3298b81c0bf29b381c0bc29db81c0b82a0381c0b42a2381c0b12a4381c0ae2a6381c0ac2a8381c0aa2a9b81c0a92ab381c0a82ad381c0a82aeb81c0a82b0381c0a82b1381c0a82b2b81c0a92b3b81c0aa2b5381c0ab2b6381c0ad2b7381c0af2b7b81c0b12b8b81c0b32b9381c0b62ba381c0b82bab81c0ba2bb381c0bd2bb381c0c02bbb81c0c22bc381c0c52bc381c0c82bc381c0ca2bc381c0cd2bc381c0d02bc381c0d32bc381c0d62bc381c0d92bbb81c0dc2bb3806eae41ba3a46e6ef1b93d46e2fc1b7c106db0c74381c0cf3b544dd8e07031ced11977b81c0c13b2c7de6e0702f0ec5247ab81c0b83af4a9f0e0702d0eb52f7db81c0b13aacd9fae0702bce99407fb81c0ac381381c0aa282381c0a9283381c0a7284381c0a6285381c0a5285b81c0a4286b81c0a4287b81c0a3288381c0a3289381c0a2289b81c0a328a381c0a328ab81c0a428b381c0a528c381c0a528cb81c0a628cb81c0a828cb81c0aa28cb81c0ac28cb81c0ad28cb81c0af2a6cda32e0702c0ea92e8cb81c0b13acc9a34e0702c8ebb1e8f381c0b33) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14935 :=
  Segment.checked (readColumns 128 0x86381c0c060281405f485381c0bf5fabd5e9e4f171612e0702fd7eae572753a59584381c0be5f2b55a9b4d95960ee0702f57aac562693453583381c0bc5e2a954984c14160ae0702f178b85c2cd66aa5525d2e4e782381c0bc5a12ce04e0703056a49380b81c0c65b11cdfee070329704537e381c0ce5d10cdf2e070349784237ab81c0d65f900de0e070369863e374b81c0de640f4da03c16c8ec5c03a172381c039274381c039275b81c038277381c038278b81c03827a381c03827bb81c03827d381c03827eb81c03927fb81c039281381c03a282381c03b283b81c03c284b81c03d285b81c03e286b81c03f287b81c041288b81c043289b81c04428ab81c04628bb81c04828c381c04b28d381c04d28db81c04f28db81c05228db81c05528db81c05828db81c05b28d381c05e28cb81c06228c381c06528bb81c06928ab81c06d289b81c071288b81c075287b81c07a286381c07e284b81c083283381c088281b81c08e280381c09327eb81c09a27d381c0a027bb81c0a729f4ade8e0702b8e852478381c0b63a2475dae070300e8d1574381c0cc3a3c3468f071a3c0468efc1a33dc68cf31a33bc68aec1a23a4688e71a1b90684e21a0b80680e019fb81c0dd29f381c0dc29eb81c0db29e381c0d929d381c0d829cb81c0d729c381c0d729b381c0d629ab81c0d5299b81c0d4298b81c0d4297b81c0d4296b81c0d3295b81c0d3294b81c0d3293b81c0d4292381c0d4291381c0d428fb81c0d528eb81c0d528d381c0d628c381c0d628ab81c0d7289381c0d8288381c0d9286b81c0da285381c0da283b81c0db282381c0dc280b81c0dd27f381c0de27db805eee0179b805dce01743805c6e010000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨160,168,288,304,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 12517 :=
  Segment.checked (readColumns 128 0x1aac816c30c5b4c016daf05b8b916eadc5bab416eac85baaf16eab45b8ab16e2a45b6a816d2985b2a516ba905aaa3169a885a2a1167284596a0163a80584a015e28056aa01572845cce017c381c0d8281b81c0d4286381c0d128a381c0ce28db81c0cc291381c0c9294381c0c6296b81c0c3299b81c0c029c381c0bd29e381c0ba2a0b81c0b82a2b81c0b62a4b81c0b42a6b81c0b22a8381c0b12aa381c0b02abb81c0af2adb81c0ae2af381c0ae2b0381c0ae2b1b81c0ae2b3381c0af2b4381c0af2b5381c0b02b6381c0b22b7381c0b42b8381c0b62b8b81c0b82b9b81c0ba2ba381c0bd2bab81c0bf2bb381c0c12bbb81c0c42bbb81c0c62bc381c0c92bc381c0cb2bc381c0ce2bc381c0d12bc381c0d42bc381c0d62bbb81c0d92bbb81c0dc2bb3806eae31ba3a06e6ed1b93cc6e0f91b73fc6d9071b543dd2e07033cecf1776b81c0c73b2475e2e070308ec3237a381c0bd3aeca9eee0702e4eb3317d381c0b63a94e5f8e0702ccdfee0702c4a02e0702bca06e0702b4a0ce0702b0a10e0702a8a14e0702a4a18e0702a0a1ce0702a0a20e07029ca24e070298a28e070298a2ce070294a30e070294a32e070298a36e070298a38e07029ca3ce07029ca3ee0702a0a40e0702a8a42e0702aca46e0702b0a993393381c0ad3aa4de6f1a8d381c0ae4acc7238e0702b8ebb1e8f381c0af3b0c8240e0702c0ecb2291381c0b03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 14557 :=
  Segment.checked (readColumns 128 0x21ee0702713858387381c09b4d954e1ae0702653252386381c0bc5e261304f485b81c0bb5da592c4c485381c0bb5da552a4a484b81c0ba5d2512848483b81c0ba5d24d2645483381c0b95ca492443482381c0cd66b0d86b95ca452241680b81c0c65d8fcdfee070331783e37db81c0d05e8f0deee070355803a378b81c0d9618e4dd2e07037990383680dc5b4361700d45cae0700d49d2e0700d09d8e0700d09dee0700d09e6e0700cc9ece0700d09f2e0700d09f8e0700d09fee0700d4a02e0700d4a08e0700d8a0ce0700dca12e0700e0a16e0700e4a1ae0700eca1ee0700f0a22e0700f8a26e0700fca2ae070104a2ee07010ca30e070114a34e070120a36e070128a38e070134a38e070140a38e070148a38e070158a36e070164a36e070170a34e070180a30e07018ca2ee07019ca2ae0701aca24e0701bca1ee0701d0a18e0701e0a14e0701f4a0ee070208a08e070220a04e0702349fee07024c9f8e0702649f4e07027c9eee0702989e8e0702b89e2e0702d8a792476b81c0c039fc6dd0e070330e83131a0c30683071a0c08682fe1a03e8680f619fbcc67cf119f3b867aec19e3a8676e819d39c672e519c39066ee219ab84668e0199b80662e0198381c0de297381c0dd296381c0dd295b81c0dc294b81c0dc293b81c0dc292b81c0dc291381c0dc290381c0dc28f381c0dc28db81c0dc28cb81c0dd28bb81c0dd28a381c0dd289381c0de287b81c0de286381c0de28538060ee0182380604e017fb805f8e017cb845eae31000703785c0db10000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨160,168,304,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 12068 :=
  Segment.checked (readColumns 128 0x196c21672f05a0b8168ad45a2b2168ac05a0ae1682b459cab166aa8596a91642a058aa7160a9c576a715a2a4401cce017c381c0d8281b81c0d4286381c0d228a381c0cf28db81c0cc290b81c0c9293b81c0c7296b81c0c4299381c0c129bb81c0bd29e381c0ba2a0b81c0b72a2b81c0b32a4b81c0b12a6b81c0af2a8b81c0ad2aab81c0ac2ac381c0ab2adb81c0ab2af381c0aa2b0b81c0aa2b2381c0aa2b3b81c0ab2b4b81c0ac2b5b81c0ad2b6b81c0ae2b7b81c0b02b8b81c0b22b9b81c0b52ba381c0b72bab81c0b92bb381c0bc2bbb81c0be2bc381c0c12bcb81c0c32bcb81c0c62bd381c0c92bd381c0cb2bd381c0ce2bd381c0d12bd381c0d42bd381c0d72bcb81c0da2bcb81c0dd2bc3806eee51bb3a86eaf01ba3dc6e4fd1b8c146dd0d74381c0cf3b6451dae07031ced51a78381c0c03b3c81e6e0702ecec9267b381c0b73b04adf2e0702d0eb9317e381c0b13ab4e1fce0702b8e994480b81c0ac381b81c0aa282b81c0a8283b81c0a6284b81c0a5285b81c0a4286b81c0a3287b81c0a2288381c0a2289381c0a128a381c0a128ab81c0a128b381c0a228bb81c0a228c381c0a328cb81c0a428d381c0a528db81c0a628db81c0a828db81c0aa28db81c0ac28db81c0ad2a84de36e0702bceaf2f8db81c0b03adca236e0702c4ec12090442210080381c0b25) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 14835 :=
  Segment.checked (readColumns 128 0x86b81c0c0602c1609f4f975616e0702fd7eae572753a59585381c0be5f2b55a9b4d959612e0702f57aac562693453584381c0bc5e2a954984c14160ee0702f178b359abd5eaa5525d2e4e783381c0b85892ce08e0702f56249381b81c0c25991ce02e070319684537fb81c0ca5b10cdf8e070339724137cb81c0d25d8fcdece0703597c3d378381c0da610f0dd2e070379903b3678e45b0381700e05c8e0700dc9cee0700d89d4e0700d89dce0700d89e2e0700d89e8e0700d89ece0700d89f2e0700d89f8e0700d89fce0700dca02e0700e0a06e0700e0a0ae0700e4a10e0700eca14e0700f0a18e0700f4a1ce0700fca20e070100a22e070108a26e070110a2ae070118a2ce070120a30e07012ca32e070134a32e070140a32e07014ca32e070158a30e070164a30e070174a2ee070180a2ce070190a2ae07019ca26e0701aca22e0701bca20e0701d0a1ce0701e0a16e0701f4a10e070208a0ae07021ca06e070234a00e0702489fae0702609f4e07027c9eee0702989e8e0702b4a7b2978b81c0b63a0c85dae0702fce871974381c0cc3a244068b0a1a2c1068aff1a2be8688f61a23cc686f01a1bb4684ea1a0ba0682e61a039067ee219f38067ae019e381c0dd29db81c0dc29d381c0db29c381c0da29bb81c0d929ab81c0d829a381c0d7299381c0d7298b81c0d6297b81c0d6296b81c0d5295b81c0d5294b81c0d5293381c0d5292381c0d5291381c0d628fb81c0d628eb81c0d628d381c0d728c381c0d728ab81c0d8289b81c0d9288381c0d9286b81c0da285381c0db284381c0dc282b81c0dd281381c0dd27f381c0de27db805f0e017a3805dee0174b805c6e010000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨168,176,288,304,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 12672 :=
  Segment.checked (readColumns 128 0x1b0c916e30c5bcbf16faf05c0b91702d85c0b31702c45c0af1702b05c0aa1702a05c0a61702905bea316f2885b8a016da7c5b29e16ba745aa9c16926c59e9b165a6858c9a16026457299159a645d8e0703754e9e37d381c0d8282b81c0d4286b81c0d128ab81c0ce28e381c0cb291381c0c8294381c0c5296b81c0c1299b81c0be29c381c0bb29e381c0b82a0b81c0b52a2b81c0b22a4b81c0b02a6b81c0ae2a8381c0ad2aa381c0ac2abb81c0ab2ad381c0ab2aeb81c0ab2b0381c0ab2b1b81c0ab2b2b81c0ac2b4381c0ac2b5381c0ae2b6381c0af2b7381c0b12b7b81c0b42b8b81c0b62b9381c0b82b9b81c0ba2bab81c0bd2bab81c0bf2bb381c0c22bbb81c0c42bbb81c0c72bc381c0ca2bc381c0cc2bc381c0cf2bc381c0d22bc381c0d52bbb81c0d82bbb81c0db2bb381c0de2bab846e8e61b9bac6e4f11b83dc6defe1b6c19c4e07036ced70e74b81c0ce3b4455dae07031cecb1b78381c0c13b1485e6e0702f4ebf277b381c0b93adcb1f2e0702d8ead337db81c0b33a74f1fce0702c4e00e0702bca04e0702b8a08e0702b0a0ce0702aca10e0702a8a14e0702a4a18e0702a0a1ce0702a0a20e07029ca24e07029ca28e070298a2ae070298a2ee07029ca30e07029ca32e0702a0a36e0702a0a38e0702a4a38e0702a8a3ae0702b0a3ae0702b4a3ce0702b8a9b328fb81c0af3aa4de6f289446a34e0702bd6b33a9d47238e0702c12bb1e8f381c0b13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 14735 :=
  Segment.checked (readColumns 128 0x21ee070281405f387381c09e4f170e1ae0702753a59386381c0be5f26d3656485b81c0bd5ea693453485381c0bc5e2613050484b81c0bc5e25d2e4e484381c0bb5da592c4b483b81c0bb5da552a49482b81c0bd5c91ce06e0703117045380b81c0c95c90cdfce070339764137d381c0d25e900dece070359803e378381c0da620f4dcee0648ec9a43a16d8e45c4e0700e49cae0700e09d2e0700e09d8e0700dc9e0e0700dc9e6e0700dc9ece0700dc9f2e0700dc9f8e0700dc9fee0700e0a02e0700e4a08e0700e4a0ce0700e8a12e0700eca16e0700f0a1ae0700f8a20e0700fca24e070104a28e070108a2ce070110a2ee070118a32e070120a36e07012ca38e070134a3ae070140a3ae070148a3ae070154a3ae070160a3ae07016ca38e07017ca36e070188a34e070198a30e0701a8a2ce0701b4a26e0701c8a20e0701d8a1ae0701eca14e070200a0ee070214a08e070228a02e07023c9fce0702549f6e07026c9f2e0702889ece0702a0a6f3079b81c0b039ec99e0e0702e0e811e76381c0c23a1459cce070340e870d1a1c1c687021a1bf4684f81a13d0682f11a03b8680ec19fba467ce719eb94678e419db88674e019cb8066ee070378a6ce070374a6ae070370a66e070370a64e07036ca60e070368a5ce070368a5ae070364a56e070364a52e070364a4ee070364a4ae070364a44e070364a40e070364a3ce070364a36e070368a32e070368a2ce07036ca28e07036ca22e070370a1ce070370a18e070374a12e070374a0ce070378a08e070378a02e017f3805f6e017c3805eae017838c4001c0de1000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨168,176,304,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 12240 :=
  Segment.checked (readColumns 128 0x663185a2bf16a2e85aab616b2cc5aeb016bab85aeac16b2a85aaa816a29c5a6a5168a9059ea3166a88594a11632805829f15da7c56a9f157a7c5d6e0703749f4e070360a08e070350a1ae070344a28e070338a36e070330a42e070324a4ee070318a5ae07030ca64e0702fca6ee0702f0a78e0702e0a82e0702d0a8ae0702c0a92e0702b4a9ae0702acaa2e0702a4aa8e0702a0ab0e07029cab6e07029cabce07029cac2e07029cac8e07029cacce0702a0ad2e0702a4ad6e0702a8adae0702b0adee0702b8ae2e0702c0ae4e0702c8ae8e0702d4aeae0702dcaece0702e8aeee0702f0af0e0702fcaf2e070304af2e070310af4e07031caf4e070328af4e070334af4e07033caf4e070348af4e070354af2e070364af2e070370af0e01bbb8c6ece81babb86e8f51b9bf06e3047036cadf0c74381c0cd3b6c49d8e070318ed51878381c0c03b4479e6e0702ececb237b381c0b73b0ca1f2e0702d0ebd2d7db81c0b13acccdfce0702b8ea73a80381c0ac381381c0aa282381c0a8283381c0a6284381c0a5285381c0a4286381c0a3286b81c0a3287b81c0a2288381c0a2289381c0a2289b81c0a228a381c0a228ab81c0a328b381c0a428bb81c0a428c381c0a528c381c0a728c381c0a928c381c0aa28c381c0ac28bb81c0ae28bb81c0af2a84d62ce0702c4ead2e8b381c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 14814 :=
  Segment.checked (readColumns 128 0x21ae0702ad2e65385b81c0ad4d988e14e0702bd3e5e384b81c0b25116ce10e0702d14a58383b81c0b754154e0ce0702e95452382b81c0be56140e06e0703055c4d381381c0c55892ce00e070321664937f381c0cc5a91cdf6e070341704537c381c0d35d90cde8e07035d7c41377b81c0db61900dcee0648f89a23d16d0f05c03b172381c03b273b81c03a275b81c03a277381c039278b81c039279b81c03927b381c03927cb81c03927e381c03a27f381c03a280b81c03b281b81c03c282b81c03d284381c03e285381c03f286381c040287381c042288381c044289381c04528a381c04728ab81c04928bb81c04b28c381c04e28cb81c05028cb81c05328d381c05628cb81c05928cb81c05c28cb81c05f28c381c06328bb81c06628ab81c06a28a381c06e289381c072288381c076287381c07b285b81c07f284381c084282b81c089281381c08f27fb81c09527e381c09b27cb81c0a127b381c0a829f4a9e6e0702c0e832278381c0b83a1c6dd8e070308e8b1473381c0d03a343068d051a340068cfa1a33d868af21a2bb8688eb1a23a0686e61a138c682e11a0b80680e070378a7ee070370a7ce07036ca78e070368a76e070360a74e07035ca70e070358a6ee070354a6ae070354a68e070350a64e07034ca62e07034ca5ee070348a5ae070348a56e070348a50e070348a4ce070348a48e070348a42e07034ca3ee07034ca38e070350a34e070350a2ee070354a28e070358a24e070358a1ee07035ca18e070360a12e070364a0ce070368a08e07036ca00e0703709fae0703749f4e0703789eee0179b805dce0174b805c8e01000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨168,176,288,304,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 12347 :=
  Segment.checked (readColumns 128 0x1a4c716ab085aebe16c2ec5b2b816d2d45b4b216d2c05b4ae16d2b05b4aa16caa05b0a716b2945aaa4169a8c5a2a2167a88598a1164a80588a015fa80570a0158a8441d8e0703749f6e07035ca0ae070350a1ce070344a2ce070338a38e07032ca46e070320a52e070314a5ee070308a68e0702fca72e0702f0a7ce0702e8a84e0702dca8ce0702d4a94e0702cca9ce0702c4aa4e0702c0aaae0702bcab2e0702b8ab8e0702b4abee0702b4ac4e0702b4ac8e0702b4acee0702b8ad2e0702b8ad8e0702bcadce0702c4ae0e0702ccae2e0702d4ae6e0702dcae8e0702e4aeae0702f0aece0702f8aeee070300af0e07030caf2e070314af2e070320af2e07032caf4e070334af4e070340af4e07034caf2e070358af2e070364af0e070370af0e01bbb886ece71babb06e8f21b93e46e2ff1b7c1dc4e07036ced90f74b81c0cd3b5459dce070318ecf1c78b81c0c13b2489e8e0702f0ec1287bb81c0b83ae4b9f4e0702d4eaf357e381c0b33a7cf9fee0702c0e02e0702b8a06e0702b4a0ce0702aca10e0702a8a14e0702a4a18e0702a0a1ce07029ca20e070298a24e070298a28e070294a2ce070294a2ee070290a32e070294a34e070294a36e070298a38e070298a3ae07029ca3ce0702a4a3ce0702a8a3ee0702aca3ee0702b0aa13490381c0ad3ab4a648e0702b8eb73c9e4763ae0702bd2bf1f8fb81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 14605 :=
  Segment.checked (readColumns 128 0x88381c09f4f974e1ee0702753a5a387381c0be5f2713857486b81c0bd5ea693454486381c0bd5ea653251485b81c0bc5e25d2e4e485381c0bb5da592c4c484381c0bb5da552a49483b81c0ba5d2c562a753a512847682b81c0bf5b114e06e0703116c43380b81c0c95b904dfce070339723f37d381c0d25e0f4dece0703597e3c378381c0da618e8dcee0648e49a23816d0dc5c036172b81c036274381c035276381c035277b81c035279381c03527ab81c03527c381c03527db81c03527f381c036280381c036281b81c037282b81c038284381c039285381c03a286381c03b287381c03d288381c03f289381c04028a381c04228b381c04428bb81c04628cb81c04928d381c04b28db81c04e28db81c05028db81c05328d381c05628d381c05a28cb81c05d28c381c06128bb81c06428b381c06828a381c06c289381c070287b81c075286381c079284b81c07e283381c083282381c089280b81c08e27f381c09427e381c09a27cb81c0a127b381c0a827a381c0af29acbde0e0702e0e792376381c0c239fc65cce07033ce81111a0c2c683061a0404680fc19fbe067ef519f3c867cf019ebb4678eb19dba4674e719cb98670e419bb8c66ce119ab80666e0199381c0de298b81c0dd297b81c0dd296b81c0dc296381c0dc295381c0db294381c0db293381c0db292381c0db291381c0db290381c0db28eb81c0db28db81c0db28cb81c0db28b381c0dc28a381c0dc288b81c0dc287b81c0dd286381c0dd284b81c0de283b81c0de282380602e017f3805f8e017cb805ece0178b8c4001c0de1000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨168,176,304,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 11933 :=
  Segment.checked (readColumns 128 0x196bc166adc59ab4166ac859ab01662b8596ad1652ac590aa162aa4582a915eaa456caa100076381c0dd27db81c0d7282b81c0d4287381c0d128ab81c0ce28e381c0cc291381c0c9294381c0c6297381c0c329a381c0c029cb81c0bd29eb81c0ba2a1381c0b72a3b81c0b32a5b81c0b02a7b81c0ae2a9381c0ad2ab381c0ab2acb81c0aa2ae381c0aa2b0381c0a92b1381c0a92b2b81c0aa2b4381c0aa2b5381c0ab2b6b81c0ac2b7b81c0ae2b8b81c0b02b9381c0b22ba381c0b42bab81c0b62bbb81c0b82bc381c0bb2bcb81c0bd2bd381c0c02bd381c0c32bdb81c0c52bdb81c0c82be381c0cb2be381c0ce2be381c0d02be381c0d32bdb81c0d62bdb81c0da2bdb81c0dd2bd3806f2e51bc3a86eef01bb3d86e8fd1b9c15c0db2b8c35d2e070334edd1476b81c0c53b6469e2e0702fced31f7a381c0bb3b3495eee0702d8ec72a7cb81c0b33afcbdf8e0702c0eb5357fb81c0ad3aa4f602e0702ace06e0702a4a0ae07029ca10e070294a14e070290a16e07028ca1ae070288a1ee070284a20e070284a24e070280a28e070280a2ae070280a2ce070284a2ee070284a30e070288a32e07028ca34e070290a34e070294a34e07029ca34e0702a4a32e0702aca32e0702b0a91428c381c0ae3a9cda30e0702bceb3308bb81c0b13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 14712 :=
  Segment.checked (readColumns 128 0x21ce0702a92c63386b81c0ac4c97ce16e0702bd3a5c385381c0b150160e12e0702d14655383b81c0b753148e0ce0702e95050382b81c0bd55134e08e0703055a4b381381c0c457920e00e070321624637f381c0cc5a110df8e07033d6e4237cb81c0d35d100deae07035d7a3f377b81c0da610f4dcee070379903c3680ec5b23a1700e45c8e0700e09cee0700e09d4e0700dc9dae0700dc9e0e0700dc9e6e0700dc9ece0700dc9f0e0700dc9f6e0700dc9fae0700e0a00e0700e4a04e0700e4a08e0700e8a0ee0700f0a12e0700f4a16e0700f8a1ae070100a1ce070104a20e07010ca24e070114a26e07011ca2ae070124a2ce070130a2ee070138a2ee070144a2ee070150a2ee07015ca2ee070168a2ce070178a2ae070184a28e070194a26e0701a0a24e0701b0a20e0701c0a1ce0701d4a18e0701e4a14e0701f8a10e07020ca0ae070220a04e0702389fee07024c9f8e0702689f4e0702809eee07029c9e8e0702bca7b2878381c0b73a047dd8e070304e851773381c0cf3a243c689091a240c688fe1a23e4686f51a1bc8686ef1a13b0682e91a0b9c680e519fb8c67ce119eb80678e070378a76e070370a74e07036ca72e070368a6ee070364a6ce070360a6ae07035ca66e070358a64e070358a60e070354a5ce070350a58e070350a54e070350a50e070350a4ce070350a46e070350a42e070350a3ee070354a38e070354a34e070354a2ee070358a2ae07035ca24e07035ca1ee070360a1ae070364a14e070368a0ee07036ca08e070370a02e0703749fce0703749f6e0703789eee0179b805dee01753805c8e01000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨160,176,256,320,90112,98304⟩ := (cutB 288 (cutA 168 (cutB 272 (cutF 94208 b0_ok b1_ok) (cutF 94208 b2_ok b3_ok)) (cutB 272 (cutF 94208 b4_ok b5_ok) (cutF 94208 b6_ok b7_ok))) (cutA 168 (cutF 94208 (cutB 304 b8_ok b9_ok) (cutB 304 b10_ok b11_ok)) (cutF 94208 (cutB 304 b12_ok b13_ok) (cutB 304 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
