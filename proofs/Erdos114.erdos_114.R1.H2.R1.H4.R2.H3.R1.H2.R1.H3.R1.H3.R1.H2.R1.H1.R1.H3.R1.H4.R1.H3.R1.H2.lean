import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
def b0 : Box := ⟨176,184,256,280,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 12771 :=
  Segment.checked (readColumns 128 0x73381c0d9274b81c0d5275b81c0d2276381c0cf277381c0cc277b81c0c9278381c0c6278b81c0c3279381c0c0279b81c0bd27a381c0bb27ab81c0b827b381c0b527b381c0b327bb81c0b027bb81c0ad27c381c0ab27c381c0a927c381c0a627c381c0a427bb81c0a227bb81c0a127b381c09f27b381c09d27ab81c09b27a381c09a279b81c098279381c097278b81c095277b81c094277381c093276381c092275381c091274b81c090273b81c08f272b81c08f271381c08e2702385b88d16c2345a48c1652305848c15da305dae070375628d37d381c0d954240e06e0703553e95385b81c0d2289381c0ce28c381c0cb28f381c0c8291b81c0c4294b81c0c1296b81c0be299381c0bb29b381c0b829d381c0b629f381c0b42a1381c0b22a3381c0b12a4b81c0b02a6b81c0af2a8381c0af2a9b81c0af2ab381c0af2ac381c0b02adb81c0b02aeb81c0b12afb81c0b22b1381c0b32b1b81c0b52b2b81c0b72b3381c0b92b4381c0bb2b4b81c0be2b5381c0c02b5381c0c22b5b81c0c42b6381c0c62b6381c0c92b6381c0cb2b6381c0cd2b6381c0d02b6381c0d22b5b81c0d52b5b81c0d72b5381c0da2b4b81c0dc2b43806cee31b33a06c8ee1b13d46c0fc1af4086b70c71b81c0d93ac455cee070344ea91d75381c0cc3a7c95d8e070320e8f2f77381c0c6378b81c0c3279b81c0c227ab81c0c027b381c0bf27c381c0be27d381c0bd27e381c0bc27f381c0bb280381c0bb281381c0ba282381c0ba283381c0b9284381c0b9285381c0b8285b81c0b8286b81c0b8287381c0b8287b81c0b8288381c0b8289381c0b728a381c0b728ab81c0b728bb81c0b628cb81c0b628eb81c0b52a14a6531188b81c0b54a5c562ae0702d0ea1188c381c0b33) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13375 :=
  Segment.checked (readColumns 128 0x21ae0702994c6b386b81c0a45219ce1ae0702894464386b81c0a050180e1ae07027d3e5d386381c09d4e968e16e0702f97c9c4e161214e0702f97c9b4d955212e0702f57a9a4d14d20ee0702f178984c14120ce0702f178974b939206e0703399cbb5da592c4c580381c0c760128dfae0703397e4837cb81c0d36011cde8e07035d8445377381c0dc63110dc6e06610c9aa421701045c8e0701009d0e0701009d8e0700fc9dee0700fc9e6e0700fc9ece0700fc9f2e0700fc9fae0700fca00e0700fca06e070100a0ce070104a10e070104a16e070108a1ce07010ca20e070114a26e070118a2ae07011ca2ee070124a32e07012ca38e070134a3ce07013ca3ee070144a42e07014ca46e070154a48e070160a48e07016ca4ae070178a4ae070184a48e070190a44e07019ca3ee0701aca36e0701bca30e0701cca28e0701dca20e0701eca18e070200a12e070210a0ae070224a04e0702389fee07024c9f8e0702649f2e0702789ece0702909e6e0702a89e0e0702c49dce0702e0a612e75b81c0c039cc81d0e070324e791671b81c0d639ec3067b0619e400676fa19d3d4672f119c3b866eeb19b3a466ae719a394664e4198b8c660e2197384658e0195b80652e0193b8064ae0191b80642e018fb8063ae018db80630e018ab84624e3187b90618e518439c60ae9180bb05f6ef10000000000000703545c0d61703605c0dc100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨184,192,256,280,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 12611 :=
  Segment.checked (readColumns 128 0x703705cae0703589cee07034c9d2e07033c9d6e0703309d8e0703249dae0703189dee07030c9e0e0703009e2e0702f49e4e0702ec9e6e0702e09e8e0702d49e8e0702cc9eae0702c09eae0702b89ece0702ac9ece0702a49ece0702989ece0702909eae0702889eae0702849e8e07027c9e8e0702749e6e07026c9e4e0702689e2e0702609e0e07025c9dee0702549dce0702509d8e07024c9d6e0702489d2e0702449cee0702409cae07023c9c6e07023c9c08e16f2345b68d16b2305a08c163a305808b15c22c5e0e0703715e8d37e381c0d853244e08e070354a18e070344a26e070338a34e070328a3ee07031ca4ae07030ca54e070300a5ee0702f4a66e0702e8a70e0702dca78e0702d4a80e0702cca88e0702c4a8ee0702bca96e0702bca9ce0702b8aa2e0702b8aa8e0702b8aaee0702b8ab4e0702b8ab8e0702bcabee0702c0ac2e0702c4ac6e0702c8acae0702d0acce0702d8ad0e0702e0ad2e0702e8ad4e0702f0ad6e0702fcad8e070304ad8e07030cadae070314adae070320adce070328adce070334adce07033cadae070348adae070350adae07035cad8e070364ad6e070370ad4e070378ad2e21b439c6cced1b2bd06c6fb1b0c086bd0c72381c0d73adc51cee070340eaf1b75381c0cb3a948dd8e070320e9b2b77b81c0c53a0ce5e2e07030cde6e0703049e8e0702fc9ece0702f89f0e0702f49f4e0702f09f8e0702ec9fce0702eca00e0702e8a04e0702e4a08e0702e4a0ce0702e0a0ee0702e0a12e0702e0a16e0702dca18e0702dca1ae0702dca1ce0702dca1ee0702dca20e0702dca24e0702dca26e0702d8a28e0702d8a2ae0702d8a2ce0702d4a32e0702d4a8d268fb81c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13474 :=
  Segment.checked (readColumns 128 0x86381c0aa551cce18e07029d4e6e386381c0a5529a8e18e07028d4666386381c0a25118ce18e070281405f385b81c0bf5fa793c5c485381c0bf5fa753a59484b81c0be5f2713857484381c0bd5ea693454483b81c0bd5ea653252482b81c0ce673158abc5e2613050681381c0c65d934dfee07032d764b37e381c0d05e128df0e0703517c48379b81c0d960918dd8e0703758c453661105ac431701085c8e0701049d0e0701049d8e0701009dee0701009e4e0701009ece0701009f2e0701009f8e0701009fee070100a04e070104a0ae070104a10e070108a14e07010ca1ae070110a1ee070114a24e07011ca28e070120a2ce070128a30e07012ca36e070134a3ae07013ca3ce070144a40e070150a44e070158a46e070164a46e070170a46e070178a48e070184a46e070194a44e0701a0a3ee0701b0a38e0701bca30e0701cca28e0701dca20e0701f0a18e070200a12e070214a0ae070228a04e07023c9fce0702509f6e0702649f0e07027c9eae0702949e6e0702ac9e0e0702c89dae0702e4a692875381c0c139cc75cee07032ce79137036ca7b0a19e410678fe19dbe0674f319cbbc670ec19bba466ce719ab94668e4199b88662e119838065ce0196b80656e070378a52e070378a4ee070378a4ce070378a48e070378a44e070378a40e070378a3ae070378a36e070378a32e018b380626e018838461ae218539060ce6181b9c5feea17d3b440000000000001c0d91703685c0dd10000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨176,184,280,304,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13319 :=
  Segment.checked (readColumns 128 0x1c0d0171b81c0cb273381c0c7274381c0c3274b81c0c0275b81c0bc276381c0b9277381c0b6277b81c0b3278381c0b0278381c0ad278b81c0aa278b81c0a8278b81c0a6278b81c0a4278b81c0a1278381c09f278381c09d278381c09b277b81c09a277381c098276b81c096276381c095275b81c093274b81c092274381c091273381c090272381c08e271381c08d2702305ba8c16ca2c5aa8a16722458e891602205dce070375708937db81c0d858a28e08e070355568b386381c0d153234e26e070335448f38cb81c0c94ea48e3ee070314a4ae070300a54e0702e8a5ee0702c8a68e07029ca70e070288a78e070280a80e070280a88e07027ca90e07027ca96e07027ca9ce070280aa4e070280aaae070284aaee070288ab4e07028cabae070290abee070294ac2e07029cac8e0702a4acae0702acacee0702b4ad2e0702c0ad4e0702c8ad6e0702d4ad8e0702dcadae0702e8adce0702f0adee0702fcae0e070308ae0e070310ae0e07031cae0e070328ae0e070334ae0e07033cae0e070348ae0e070354adee070360adce07036cadce070378adae11b63986d4ec1b4bcc6cefa1b2c0dc6e070360ec70a73b81c0ce3b0445d4e070320ebd1776b81c0c43adc71dee070300eaf2278b81c0bd3a9ca1e8e0702ece9b2f7b381c0b83a24e5f0e0702dcdf2e0702d49f6e0702d09fae0702cc9fee0702c8a00e0702c8a04e0702c4a08e0702c4a0ae0702c4a0ee0702c0a12e0702c0a16e0702c0a1ae0702bca1ce0702c0a1ee0702c0a22e0702c0a24e0702c4a26e0702c4a26e0702c8a28e0702cca28e0702d0a28e0702d4a2ae0702d4a8d2a8bb81c0b63a64c6632391c7239168b381c0b66) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 14907 :=
  Segment.checked (readColumns 128 0x214e0702a15070384b81c0a6531b0e12e07030984a4521a1212e07030984a351995210e07030582a150989210e07030180a05017d20ee0702fd7e9e4f17120ce0702fd7e9d4e96920ae0702f97c9c4e15d208e0702f97cad56a6d3655581381c0c25d94ce02e07031d765137f381c0cc5e13cdf6e0703417a4d37c381c0d45f92cde6e0703618449377381c0dc63120dc6e06611c9aa4616f9145c6e0701109cee07010c9d4e07010c9dce0701089e2e0701089e8e0701089eee0701089f4e0701089fae070108a00e070108a06e07010ca0ce070110a12e070110a16e070114a1ce070118a20e070120a26e070124a2ae070128a30e070130a34e070138a3ae070140a3ee070148a42e070150a48e070158a4ae070160a4ce07016ca4ee070178a50e070184a52e070190a54e07019ca56e0701a8a58e0701b8a5ae0701c4a5ce0701d4a5ae0701e4a48e0701f4a30e070208a22e070218a16e07022ca0ce070240a752f81381c09639f4adfce07026ce83277d381c0a13a1c91ece07029ce892079b81c0ae3a346ddee0702d4e8f1676381c0bd3a4441d0e07031ce930971b81c0d53a4c04692fb1a43d068eef1a3ba868ce71a2b90688e11a1b80684e070374a82e070370a80e070368a7ee070364a7ae070360a78e07035ca74e070358a72e070354a6ee070350a6ce070350a68e07034ca64e07034ca60e07034ca5ce070348a58e070348a54e070348a50e07034ca4ae07034ca46e070350a40e070350a3ae070354a36e070358a30e07035ca2ae070360a24e070364a1ee070368a18e07036ca12e070370a0ce070370a06e070374a00e0703789fae017d3805ece0179b845dee2100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨176,184,280,304,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12998 :=
  Segment.checked (readColumns 128 0x6fb385c4e0703209c8e0703109cce0703009d0e0702f49d2e0702e89d4e0702d89d6e0702cc9d8e0702c09d8e0702b89dae0702ac9dae0702a49dae07029c9dae0702949dae07028c9d8e0702849d8e07027c9d6e0702749d6e07026c9d4e0702649d2e0702609d0e0702589cce0702549cae0702509c6e07024c9c0921702445ba9016d23c5ac8e168a345968c16223057a8b177381c0dc5aa30df6e0703615a8e382381c0d453240e18e0703453e9438a381c0ce28d381c0ca290381c0c6293381c0c2295b81c0bd298381c0b729ab81c0b229cb81c0ad29f381c0aa2a1381c0a72a2b81c0a62a4b81c0a52a6b81c0a42a8381c0a42a9b81c0a42ab381c0a42acb81c0a52ae381c0a62af381c0a72b0b81c0a82b1b81c0a92b2b81c0ab2b3b81c0ad2b4b81c0af2b5b81c0b12b6381c0b42b6b81c0b62b7381c0b92b7b81c0bb2b8381c0be2b8b81c0c02b8b81c0c32b9381c0c62b9381c0c82b9381c0cb2b9381c0ce2b9381c0d02b9381c0d32b9381c0d62b8b81c0d92b8381c0dc2b8381c0de2b7b886dae71b63b46d6f41b4bec6cf0471b81c0d83b2c31d0e070338ec51275b81c0c83afc61dae07030ceb91e78381c0bf3acc91e4e0702f0ea92a7ab81c0ba3a7cc5eee0702e0e8b3c7cb81c0b637db81c0b427eb81c0b327f381c0b2280381c0b1281381c0b1282381c0b0282b81c0af283b81c0af284b81c0af285b81c0ae286b81c0ae287b81c0ae288381c0ae288b81c0ae289b81c0ae28a381c0af28ab81c0af28ab81c0b028b381c0b128b381c0b228b381c0b328b381c0b42a44b230e0702d0e9d228db81c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 14699 :=
  Segment.checked (readColumns 128 0x85b81c0a7539b4e16e0702954a69385381c0c26128d4666484b81c0c160a894463484b81c0c0602814060484381c0c0602c1609f4f97560ee0702fd7eae572753a5a583b81c0be5f2b55a9c4e15d60ae0702f97cb65b2b55a9b4d955a08e0702fd6e52381b81c0c45b940e02e070321704e37f381c0cc5d130df8e070341784a37c381c0d45f124de8e0703618247377381c0dc62918dc6e0659109a84316f1085c6e0701049cce0701049d4e0701009dae0701009e0e0700fc9e6e0700fc9ece0700fc9f2e0700fc9f8e0701009fee070100a04e070104a0ae070104a0ee070108a14e07010ca18e070110a1ee070114a22e07011ca28e070120a2ce070128a30e070130a36e070134a3ae07013ca3ee070148a42e070150a44e070158a46e070164a48e070170a48e07017ca4ae070188a4ae070194a4ae0701a4a4ae0701b0a48e0701c0a44e0701cca3ce0701dca30e0701f0a24e070200a1ae070214a12e070228a0ae07023ca02e0702509fae070268a75307d381c0a039fca5ece070298e832479b81c0ad3a1c7de0e0702d0e891a76b81c0bd3a344dd2e070318e8f0c71b81c0d53a3c0c68efd1a33dc68cf21a2bb8688ea1a239c686e41a1388682e01a0381c0de29f381c0dd29eb81c0dc29e381c0da29db81c0d929cb81c0d829c381c0d829b381c0d729a381c0d6299b81c0d6298b81c0d5297b81c0d5296b81c0d5295b81c0d5294b81c0d5293b81c0d5292b81c0d5291381c0d6290381c0d628eb81c0d728d381c0d828c381c0d828ab81c0d9289381c0da287b81c0db286381c0db284b81c0dc283381c0dd281b81c0de2803805fae017d3805eee0179b845e0e2100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨184,192,280,304,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13206 :=
  Segment.checked (readColumns 128 0x1c0ce171381c0c9272b81c0c5273381c0c1274381c0bd275381c0ba275b81c0b6276381c0b3276b81c0b0277381c0ad277381c0ab277b81c0a9277b81c0a6277b81c0a4277b81c0a2277381c0a0277381c09e277381c09c276b81c09a276381c098275b81c096275381c095274b81c093274381c092273381c091272b81c090271b81c08e2702345be8c16e22c5b08b169a2859889162a2057c88178b81c0dc5aa24dfae0703615e8a382b81c0d454a2ce1ae070341488d38a381c0cd4fa40e34e070324a40e070310a4ce070300a56e0702e8a60e0702cca6ae07029ca72e070278a7ce070278a82e070274a8ae070274a92e070274a98e070278aa0e070278aa6e07027caace070280ab2e070280ab6e070288abce07028cac0e070290ac6e070294acae07029cacee0702a8ad0e0702b0ad4e0702bcad6e0702c4adae0702d0adce0702d8adee0702e4ae0e0702ecae0e0702f8ae2e070304ae2e070310ae4e070318ae4e070324ae4e070330ae4e07033cae4e070348ae2e070350ae2e07035cae0e070368adee070374adce01b6b946d8ec1b5bcc6d2fa1b3c0dc6e070354ecb0a73b81c0cd3b1c45d4e07031cec11676b81c0c33aec6de0e0702fceb52079381c0bc3ab499e8e0702e8ea32b7b381c0b83a5ccdf0e0702d8df4e0702d09f8e0702cc9fae0702c89fee0702c4a02e0702c4a04e0702c0a08e0702c0a0ae0702c0a0ee0702c0a12e0702bca14e0702bca18e0702bca1ce0702bca1ee0702bca20e0702bca22e0702bca24e0702c0a24e0702c4a26e0702c8a24e0702cca24e0702d0a24e0702d4a7f3589381c0b53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 14788 :=
  Segment.checked (readColumns 128 0x214e0702b92a78385381c0af4d1cce12e0702c13c6f384381c0b2511ace10e0702cd4c68383b81c0b554990e0ee0702e15861383381c0ba57178e0ae0702f5605c382381c0c059164e06e0703116857381381c0c75a950e00e07032d6e5237eb81c0ce5c940df4e070349764e37bb81c0d65f130de4e070365844b376381c0dd63124d9a4816b11c5be46171b81c045273b81c044275381c044276b81c043278381c043279b81c04327bb81c04327cb81c04327e381c04327fb81c044281381c044282b81c045284381c045285381c046286b81c047287b81c049289381c04a28a381c04b28bb81c04d28cb81c04f28db81c05028f381c052290381c055291381c057292381c059292b81c05c293381c05f293b81c062293b81c065294381c068294b81c06b294b81c06f295381c072295381c076295b81c07a294381c07e28cb81c082288b81c087285b81c08c29b4ca0ce070244e772d80b81c09639f4a5fae070270e83267cb81c0a23a1c89ece0702a0e891f79381c0af3a3469dee0702d8e8f1575b81c0bf3a443dcee070324e910770368a90ff1a43e4690f31a3bb468ce91a339468ae21a2380686e070378a84e070370a82e07036ca80e070364a7ce070360a7ae07035ca78e070358a74e070354a72e070350a6ee07034ca6ae070348a68e070348a64e070344a60e070344a5ce070344a58e070344a54e070344a50e070344a4ae070344a46e070348a40e07034ca3ae07034ca36e070350a30e070354a2ae070358a24e07035ca1ee070360a18e070364a12e070368a0ce07036ca06e070370a00e0703749fae0703789f4e017bb805e8e01783805d8e11000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨184,192,280,304,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 12894 :=
  Segment.checked (readColumns 128 0x1bccb1703185c6e0703089cae0702f89cce0702ec9cee0702dc9d2e0702d09d2e0702c49d4e0702b89d4e0702b09d6e0702a89d6e07029c9d6e0702949d6e07028c9d4e0702849d4e07027c9d2e0702749d2e07026c9d0e0702649cee0702609cce0702589cae0702549c6e0702509c4e07024c9c09216f2445b69016c23c5a88e167a345908c1612305768c179381c0db59234dfae07035d548e383381c0d451a44e1ce070340a2ae070334a36e070324a42e070318a4ee070304a58e0702f4a62e0702e0a6ce0702c4a76e0702b0a7ee0702a0a86e070298a8ee070290a94e07028ca9ce07028caa2e070288aa8e07028caaee07028cab4e070290abae070290ac0e070294ac4e070298ac8e0702a0acee0702a8ad0e0702b0ad4e0702b8ad8e0702c0adae0702ccadee0702d4ae0e0702e0ae2e0702e8ae4e0702f4ae4e0702fcae6e070308ae6e070314ae8e07031cae8e070328ae8e070334ae8e070340ae8e070348ae6e070354ae6e070360ae4e07036cae2e070378ae0e21b7b9c6dced1b6bd06d6fc1b4c11c8e070354ecf0c74381c0cd3b2c49d6e07031cec51877381c0c23afc75e0e0702fceb92279b81c0bb3ac4a1eae0702e4ea72e7bb81c0b73a6cd5f2e0702d4df6e0702cc9fae0702c89fee0702c4a02e0702c0a04e0702c0a08e0702bca0ce0702bca0ee0702b8a12e0702b8a16e0702b8a18e0702b4a1ce0702b4a20e0702b4a22e0702b4a24e0702b4a26e0702b4a28e0702b8a28e0702bca28e0702c0a28e0702c4a28e0702c8a28e0702cca83378a381c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 14543 :=
  Segment.checked (readColumns 128 0x86381c0ad491d8e16e0702b92e71385381c0b04e1b4e12e0702c93e69384b81c0b351994e10e0702d94c62383b81c0b85497ce0ee0702ed565c383381c0be56964e0ae0703055e57381b81c0c458950e04e07031d6652380381c0cb5a940dfce0703396e4e37db81c0d25d130deee0703557a4a379b81c0d960920dd8e0703758a473661145aa4416f10c5c6e07010c9cce0701089d2e0701049dae0701049e0e0701049e6e0701009ece0701009f2e0701049f8e0701049fce070104a02e070108a08e070108a0ce07010ca12e070110a16e070114a1ce070118a20e070120a26e070124a2ae07012ca2ee070130a32e070138a36e070140a3ce070148a40e070154a42e07015ca42e070168a44e070174a46e070180a46e07018ca46e070198a46e0701a4a44e0701b4a42e0701c4a3ee0701d0a3ae0701e0a30e0701f0a24e070204a1ae070218a10e07022ca08e070240a00e0702549fae07026ca772d7cb81c0a139fca1ece07029ce832379381c0ae3a1c79dee0702d8e891876381c0be3a2c49d0e070324e8d0a70368a8f021a33f068cf61a2bc068aec1a23a4686e61a138c682e11a038067ee070374a7ce070370a7ae07036ca78e070364a74e070360a72e07035ca6ee070358a6ce070358a68e070354a66e070350a62e070350a5ee070350a5ae07034ca56e07034ca52e07034ca4ee07034ca4ae070350a44e070350a40e070354a3ae070354a34e070358a2ee07035ca2ae07035ca24e070360a1ee070364a18e070368a12e07036ca0ce070370a08e070374a02e0703749fce0703789f4e017bb805e8e0178b805dae11000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨176,184,304,328,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 12821 :=
  Segment.checked (readColumns 128 0x1b2c716f3045c0bc171381c0b8271b81c0b5272381c0b2272b81c0af272b81c0ac273381c0a9273381c0a7273381c0a4273381c0a2273381c0a0272b81c09e272b81c09c272381c09a271b81c099271381c0972702585bc9416e24c5b29216b2445a290165a3c58a8e15f2345dce0703756a8e37d381c0d956a3ce06e0703554c92385b81c0d24f258e24e07033ca30e07032ca3ce07031ca48e07030ca52e0702f8a5ce0702e4a66e0702cca70e0702aca78e07028ca80e070278a88e070268a90e070260a98e070260a9ee070264aa4e070264aace070268ab0e07026cab6e070274abce070278ac0e07027cac6e070284acae07028cacee070294ad2e0702a0ad6e0702a8ad8e0702b4adae0702bcadee0702c8ae0e0702d4ae2e0702dcae4e0702e8ae4e0702f4ae6e070300ae6e07030cae8e070318ae8e070320ae8e07032cae8e070338ae8e070348ae6e070354ae6e070360ae4e07036cae4e070378ae2e21b83a06def01b6bdc6d90071381c0d83b5421cee070334ed10d75381c0c73b2c4ddae070304ec71778381c0bd3b0471e4e0702e4ebb207ab81c0b63ad495eee0702d0ead2a7cb81c0b13a8cbdf6e0702bce95367eb81c0ad37fb81c0ac280381c0ab281381c0aa281b81c0a9282381c0a9282b81c0a8283b81c0a8284381c0a8284b81c0a8285381c0a9285b81c0a9285b81c0aa286381c0ab286b81c0ab287381c0ac287381c0ae287b81c0af287b81c0b1287381c0b2287381c0b4287381c0b5286b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 14808 :=
  Segment.checked (readColumns 128 0x84381c0b5283381c0b7471ece0ae0702e52875382381c0bb4c9c0e06e0702f53a6c381381c0bf501a0e02e0703054865380381c0c453988dfee070319545f37f381c0c956970dfae07032d605a37e381c0ce5995cdf4e0703456c5537c381c0d35c94cdeae0703597851378b81c0d96013cdd8e070371884e371b81964c26a12c5b84a171381c049272b81c048274381c047275381c046276b81c046278381c046279b81c04527b381c04527cb81c04627db81c04627f381c046280381c047281b81c047282b81c048284381c049285381c04a286b81c04b287b81c04d288b81c04e28a381c05028b381c05128c381c05328d381c05528e381c05728f381c05a28fb81c05c28fb81c05f290381c062290b81c065290b81c068290b81c06b290b81c06f290381c07228fb81c07628eb81c07a28d381c07e28b381c082289381c08629ccb21ce07022ce7d2784b81c0903a149a08e070254e892480381c09a3a2c89f6e070280e8f207bb81c0a63a4471e8e0702b4e951978381c0b43a5c51d8e0702f4e970e74381c0c73a641dc6e070354e9aff1a63e4698f21a63b0696e71a5b8c694e01a4b81c0de2a4b81c0dc2a4381c0da2a3b81c0d82a3381c0d62a2b81c0d42a1b81c0d32a1381c0d12a0b81c0d02a0381c0cf29f381c0cd29eb81c0cc29db81c0cc29cb81c0cb29c381c0ca29b381c0ca29a381c0c9299381c0c9298381c0c9297381c0c9295b81c0c9294b81c0ca293381c0ca291b81c0cb290b81c0cc28f381c0cd28db81c0ce28c381c0cf28b381c0d0289b81c0d1288381c0d2286b81c0d4285381c0d5283b81c0d7282381c0d8280381c0da27eb81c0db27d381c0dc27bb81c0de279b81c0de277b805d6e0173b805c6e0100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨176,184,304,328,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12529 :=
  Segment.checked (readColumns 128 0x1aac716cb005b8bb16f2e05c0b41702c45c0ae171381c0ab271381c0a9271381c0a6271381c0a42702885c0a01702785be9d16f26c5b89a16d2605b09716aa585a295166a5058e93160a4857691177381c0dc58a48df6e0703615095382381c0d5286381c0d2289b81c0cf28cb81c0cb28fb81c0c8292b81c0c4295381c0c0297b81c0bc29a381c0b729cb81c0b129eb81c0ab2a1381c0a62a3381c0a12a5381c09e2a6b81c09c2a8b81c09d2aa381c09d2abb81c09e2ad381c09e2aeb81c09f2b0381c0a02b1381c0a22b2b81c0a32b3b81c0a52b4b81c0a72b5b81c0a92b6381c0ac2b7381c0ae2b7b81c0b12b8b81c0b32b9381c0b62b9b81c0b92ba381c0bb2ba381c0be2bab81c0c12bab81c0c42bb381c0c72bb381c0ca2bb381c0cd2bb381c0d02bb381c0d32bab81c0d62bab81c0d92ba381c0dc2b9b806e6e41b93a86e0f11b7be46db0171381c0d73b5c25cee070334ed30f75b81c0c63b3c51dce070304ecb1978381c0bd3b1479e6e0702e4ebf237ab81c0b63adc9df0e0702cceaf2c7d381c0b03a94c9f8e0702b8e973a7f381c0ad380381c0ab280b81c0aa281b81c0a9282381c0a8283381c0a7283b81c0a7284381c0a7284b81c0a7285b81c0a7286381c0a7286b81c0a8286b81c0a8287381c0a9287b81c0aa288381c0aa288381c0ac288381c0ad288381c0af288381c0b0288381c0b2287b81c0b3287381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14639 :=
  Segment.checked (readColumns 128 0x214e0702cca10e0702d51a77383381c0b7499c8e0ae0702e92e6d382381c0bc4d9a4e06e0702f93e65381381c0c151188e02e07030d4a5f380381c0c554170dfee070321565937eb81c0cb5715cdf8e070335625537d381c0d05a148df0e07034d6e5037ab81c0d65d938de4e0703657e4d376b81c0dc6212cdc6e0651249a64816d91c5c046172381c045273b81c044275381c044276b81c043278381c043279381c04327ab81c04327c381c04327d381c04327eb81c04427fb81c044281381c045282381c046283b81c047284b81c048285b81c049286b81c04a287b81c04c289381c04d28a381c04f28b381c05128c381c05328d381c05528db81c05828db81c05a28e381c05d28e381c06028eb81c06328e381c06628e381c06a28db81c06d28d381c07128cb81c07428bb81c07828a381c07c288b81c080287381c085285b81c089283b81c08e29dcbe06e07024ce7f2b7fb81c0993a14a1f6e07027ce89247bb81c0a53a3481e8e0702b0e8f1c78381c0b43a4c5ddae0702f0e951174b81c0c63a5429c6e070354e97021a5bec696f51a53bc694ea1a4b98692e31a438068ee070378a8ce070370a8ce070368a8ae070360a88e07035ca84e070354a82e070350a80e070348a7ee070344a7ae070340a78e07033ca74e070338a72e070334a6ee070334a6ae070330a66e070330a64e07032ca60e07032ca5ae07032ca56e07032ca50e070330a4ce070330a46e070334a42e070334a3ce070338a36e07033ca30e070340a2ce070344a26e070348a20e07034ca1ae070354a14e070358a0ee07035ca08e070364a02e0703689fce07036c9f4e0703749eee0703789e8e01783805d8e0173b805c6e0100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨184,192,304,328,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12796 :=
  Segment.checked (readColumns 128 0x1aec516dafc5bcbb1702dc5c0b3171381c0b0271b81c0ad272381c0aa272381c0a8272381c0a5272381c0a3272381c0a1271b81c09f271b81c09d271381c09b2702645c09816f2585b89516d2505ae92169a4459e90164a3c5868e15e2385e2e070371648f37e381c0d855240e0ae0703554694386381c0d1289b81c0ce28cb81c0cb28fb81c0c7292b81c0c3295381c0be297b81c0b929a381c0b329cb81c0ad29eb81c0a52a0b81c09f2a2b81c09c2a4b81c0992a6b81c0982a8381c0972aa381c0982abb81c0992ad381c09a2ae381c09c2afb81c09d2b1381c09e2b2381c0a02b3381c0a22b4381c0a42b5381c0a72b6381c0a92b6b81c0ac2b7b81c0ae2b8381c0b12b8b81c0b42b9381c0b72b9b81c0b92ba381c0bc2ba381c0bf2bab81c0c22bab81c0c52bab81c0c82bab81c0cb2bab81c0ce2bab81c0d12bab81c0d42ba381c0d72ba381c0db2b9b81c0de2b93886e2e81b83c06def81b6c05c6e070354ed90873b81c0cc3b5435d6e070314ecf1277381c0c03b2c5de0e0702f0ec51b79b81c0b83afc7dece0702d4eb9237c381c0b33acc9df4e0702c0eab2c7e381c0ae3a7cc9fce0702b0e913a80381c0ab380b81c0aa281b81c0a9282381c0a8283381c0a7283b81c0a7284381c0a7284b81c0a7285381c0a7285b81c0a7285b81c0a8286381c0a9286b81c0aa286b81c0aa287381c0ab287381c0ad287381c0ae287381c0b0287381c0b1287381c0b3286b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14643 :=
  Segment.checked (readColumns 128 0x214e0702d0a10e0702d8a0ce0702e0a0ae0702e91a7b381b81c0bd499d0e04e0702fd306f380b81c0c14e1ace00e07030d406737fb81c0c651990dfce0703214e6137eb81c0ca55178df8e0703355a5c37db81c0cf58164df2e070349685737bb81c0d45b954de8e07035d7653378381c0da5f944dd6e070375884f3659345a84c16e92c5c04a172381c049273b81c048275381c048276b81c047277b81c047279381c04727ab81c04727c381c04727d381c04727eb81c04727fb81c048281381c048282381c049283b81c04a284b81c04b285b81c04c287381c04e288381c04f289381c05128a381c05228b381c05428cb81c05628db81c05828e381c05b28eb81c05d28eb81c06028f381c06328f381c06628fb81c06928f381c06c28f381c07028eb81c07328e381c07728d381c07b28bb81c07f289b81c083288381c087286381c08c29e4a60ee070244e832581b81c0963a1c8dfee07026ce8b217db81c0a13a3c7deee07029ce911b79b81c0ae3a4c61dee0702d8e951376381c0be3a5c35cee070324e990670368a98fe1a63dc698f01a5ba8696e61a5388692e01a4b81c0dd2a4381c0db2a3b81c0d92a3381c0d72a2b81c0d52a2381c0d32a1b81c0d22a1381c0d02a0381c0cf29fb81c0cd29f381c0cc29e381c0cb29db81c0ca29cb81c0c929bb81c0c929ab81c0c829a381c0c8299381c0c7298381c0c7296b81c0c7295b81c0c8294381c0c8293381c0c8291b81c0c9290381c0ca28f381c0cb28db81c0cc28c381c0cd28ab81c0ce289381c0cf287b81c0d1286381c0d2284b81c0d4283381c0d5281b81c0d7280381c0d827eb81c0da27d381c0db27b381c0dd279b81c0de277b805d6e0173b805c4e010000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨184,192,304,328,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 12518 :=
  Segment.checked (readColumns 128 0x1a4c616bafc5b4ba16e2d85bab316f2bc5bead1702a85c0a71702945bea316fa845bc9f16ea745b89c16d2685b09916b2605a696167a545949416224c57e9215c2485e2e07036d5c9437eb81c0d751a60e0ae070350a1ae070344a28e070338a34e07032ca40e070320a4ce070310a56e070300a60e0702f0a6ae0702dca74e0702c8a7ce0702b4a86e07029ca8ee070288a96e07027ca9ee070270aa4e07026caaae070270ab0e070270ab6e070274abce070278ac2e07027cac6e070280acce070288ad0e070290ad4e070298ad8e0702a4adce0702acadee0702b4ae2e0702c0ae4e0702ccae6e0702d4ae8e0702e0aeae0702ecaece0702f8aece070300aeee07030caeee070318aeee070324aeee070330aeee07033caeee070348aeee070354aece070360aece070370aeae01ba38c6e6ea1b93c46e2f91b7c09c6e070354edb0974381c0cb3b5c3dd6e070314ed31477381c0c03b3c61e2e0702f0ec91d7a381c0b83b0c85ece0702d4ebd257cb81c0b23ad4a9f6e0702c0ead2f7eb81c0ad3a8cd5fee0702b0e8f3f80b81c0aa381b81c0a9282381c0a8283381c0a7283b81c0a6284381c0a6284b81c0a6285381c0a6285b81c0a6286381c0a6286b81c0a6287381c0a7287b81c0a8287b81c0a9288381c0a9288381c0ab288381c0ac288381c0ae288381c0b0287b81c0b1287b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14499 :=
  Segment.checked (readColumns 128 0x218e0702c8a14e0702d4a10e0702dca0ce0702e51877382b81c0bb491c4e06e0702f92c6c381381c0c04d1a0e02e0703093c65380381c0c551184dfee07031d4a5e37f381c0c95416cdfae070331585937db81c0cf57958df2e070345645437bb81c0d45b148de8e07035d7450378b81c0da5f138dd6e070375884c36592c5a64916e1205c047172381c046273b81c046274b81c045276381c045277b81c044278b81c04427a381c04427bb81c04427cb81c04427e381c04527f381c045280b81c046281b81c047282b81c048284381c049285381c04a286381c04b287381c04d288381c04e289381c05028a381c05228b381c05428c381c05628cb81c05928d381c05b28d381c05e28d381c06128db81c06428d381c06728d381c06b28cb81c06e28c381c07228b381c07528a381c079289381c07d287b81c081286381c086284b81c08b283381c08f29d4be04e070254e7f2a7f381c09a3a1499f4e070280e89237bb81c0a73a2c7de6e0702b4e8f1b78381c0b53a4459d8e0702f8e931074381c0c83a5421c0da2a5400694fa1a53cc694ee1a4ba4692e51a438868ee01a3b81c0dd2a3381c0db2a2b81c0d92a2381c0d72a1b81c0d62a1381c0d42a0b81c0d329fb81c0d129f381c0d029eb81c0cf29db81c0ce29d381c0cd29c381c0cc29bb81c0cb29ab81c0cb299b81c0ca298b81c0ca297b81c0ca296b81c0ca295381c0ca294381c0ca292b81c0cb291b81c0cb290381c0cc28f381c0cd28db81c0cd28c381c0ce28ab81c0cf289381c0d1288381c0d2286b81c0d3285381c0d4283b81c0d6282381c0d7280381c0d927eb81c0da27d381c0dc27bb81c0dd279b81c0de2783805d8e0173b805c6e010000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨176,184,328,352,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 12561 :=
  Segment.checked (readColumns 128 0x682fc5a8b916bad05b0b016cab45b4aa16d2a05b4a516ca8c5b0a116ba7c5aa9e16927059e9a165a6458c9716025857495177381c0dc5825cdf4e070365489c381381c0d6285381c0d3288b81c0d028bb81c0cd28eb81c0ca291b81c0c6294381c0c2296b81c0be299381c0ba29bb81c0b529db81c0af29fb81c0aa2a1b81c0a52a3b81c0a12a5b81c09e2a7b81c09c2a9381c09a2ab381c0992acb81c0992ae381c0992afb81c0992b0b81c09b2b2381c09c2b3381c09e2b4381c0a02b5381c0a32b6381c0a62b6b81c0a82b7b81c0ab2b8381c0ae2b9381c0b02b9b81c0b32ba381c0b62bab81c0b92bab81c0bc2bb381c0bf2bb381c0c22bbb81c0c52bbb81c0c82bbb81c0cb2bbb81c0cf2bbb81c0d22bbb81c0d52bb381c0d92bb381c0dc2bab806e8e51b9bb46e4f61b8bfdc4e07035cedf0573b81c0cc3b6c2dd4e070314ed70f77381c0bf3b4c51e2e0702ececf177a381c0b63b2c6deee0702ccec51e7d381c0af3afc89f8e0702b0eb9257fb81c0aa3ac4a602e07029cea92e81b81c0a53a74ce0ae07028ce8b3c83381c0a1384381c0a0284b81c09f285381c09d285b81c09c286381c09b286381c09b286b81c09a286b81c09a286b81c09b286b81c09b286b81c09d286b81c09e286b81c0a3286381c0a7286381c0aa285b81c0ad285b81c0b0285b81c0b2285381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 14529 :=
  Segment.checked (readColumns 128 0x214e0702dca10e0702e4a0ae0702eca06e0702f4a02e0702fd108037fb81c0c1491d8dfce0703112e7137e381c0c64e1b0df6e070325406937cb81c0cb52194df0e070339506237bb81c0d05617cdece07034d605d37a381c0d55a168de4e07035d7058377b81c0da5e958dd6e0703718454371b8192522691445b24f16f9385c4e0701349cae0701309cee07012c9d2e07012c9d8e0701289dce0701289e2e0701289e6e0701289eae0701289f0e0701289f4e0701289f8e07012c9fee07012ca02e070130a06e070134a0ae070138a10e07013ca14e070144a18e070148a1ce070150a20e070154a24e07015ca28e070164a2ae070170a2ce070178a2ce070184a2ee070190a2ee07019ca2ee0701a8a2ee0701b4a2ee0701c0a2ce0701d0a2ae0701dca26e0701eca22e0701fca1ee07020ca18e07021ca12e070230a0ae070240a792d81381c0953a0c9dfee07026ce8b237db81c0a03a3c7df0e070298e951b7a381c0ad3a5c5de0e0702d0e9b1276b81c0bc3a7435d2e070318e9d0671b81c0d53a7bf869ef71a7bc069eea1a739469ce11a6b81c0de2a6b81c0dc2a6381c0d92a6381c0d72a5b81c0d52a5381c0d22a4b81c0d02a4381c0cf2a3b81c0cd2a3381c0cb2a2b81c0c92a1b81c0c82a1381c0c72a0381c0c529fb81c0c429eb81c0c329e381c0c229d381c0c229c381c0c129b381c0c029a381c0c0298b81c0c0297b81c0c0296381c0c0295381c0c1293b81c0c1292b81c0c2291381c0c328fb81c0c428e381c0c528cb81c0c628b381c0c7289b81c0c9288381c0cb286b81c0cd285381c0cf283381c0d1281b81c0d327fb81c0d527e381c0d827c381c0da27a381c0dc278381c0dd275b805cae0100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨176,184,328,352,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 12286 :=
  Segment.checked (readColumns 128 0x19cba1682d45a4b21692b85a6ac1692a45a4a7168a9459ea3166a84592a0162a785809d15da6c56a9b177381c0dc53a84df4e070360a06e070354a16e07034ca24e070340a30e070334a3ce070328a48e07031ca52e070310a5ce070300a66e0702f0a70e0702e0a78e0702cca82e0702bca8ae0702a8a92e070298a9ae07028caa0e070280aa8e070278aaee070274ab6e070270abce07026cac0e07026cac6e070274acae070278ad0e070280ad4e070288ad8e070294adce07029cadee0702a8ae2e0702b0ae4e0702bcae6e0702c8aeae0702d4aece0702dcaece0702e8aeee0702f4af0e070300af0e07030caf2e070318af2e070324af2e070330af2e070340af2e07034caf0e070358af0e070368aeee070374aeee11bb39c6eaef1ba3dc6e50071381c0d73b8c1dcee070330edf0c75b81c0c53b6c45dce0702fced71578b81c0ba3b4c65e8e0702d8ecd1d7bb81c0b23b1c85f4e0702bcec1247eb81c0ac3aeca1fee0702a4eb32c80b81c0a73aacc606e070290e9f3782b81c0a2383b81c0a1284b81c09f285381c09e285b81c09d286381c09c286b81c09b287381c09a287381c099287381c099287b81c09a287b81c09b287b81c09c287b81c09d287381c0a1287381c0a5286b81c0a9286b81c0ac286b81c0ae286381c0b0286381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 14424 :=
  Segment.checked (readColumns 128 0x218e0702d4a12e0702dca0ee0702e4a08e0702eca04e0702f9127a380b81c0c0489c8dfee07030d2c6d37eb81c0c54d9a4df8e0703213e6537d381c0ca51988df2e0703354e5f37c381c0cf55970dece0703495e5a37a381c0d45995cde4e07035d6e55377b81c0d95e14cdd6e0703718251371b81904f2689385b04d16f92c5c4e0701289c8e0701249cee0701249d2e0701209d6e0701209dce07011c9e0e07011c9e4e07011c9eae07011c9eee07011c9f2e0701209f6e0701209fae070124a00e070128a04e07012ca08e070130a0ce070134a10e070138a14e070140a18e070144a1ce07014ca20e070154a22e07015ca24e070168a26e070170a28e07017ca28e070188a28e070194a28e0701a0a28e0701aca26e0701b8a24e0701c8a22e0701d8a20e0701e4a1ce0701f4a18e070208a12e070218a0ee070228a08e07023ca02e070250a77307f381c0993a0ca5f6e07027ce8b237c381c0a53a3c7de8e0702b0e931a78b81c0b33a5c55dae0702ece991074b81c0c63a6c25c6e070350e9b011a6be869af31a6bb469ae81a6b90698e11a6381c0de2a5b81c0dc2a5381c0d92a5381c0d72a4b81c0d52a4381c0d32a3b81c0d12a3381c0cf2a2b81c0ce2a2381c0cc2a1b81c0cb2a0b81c0c92a0381c0c829f381c0c729eb81c0c629db81c0c529cb81c0c429c381c0c329b381c0c3299b81c0c2298b81c0c2297b81c0c2296381c0c3295381c0c3293b81c0c3292b81c0c4291381c0c528fb81c0c628e381c0c728cb81c0c828b381c0c9289b81c0cb288381c0cc286b81c0ce285381c0d0283b81c0d2281b81c0d4280381c0d627e381c0d827cb81c0da27a381c0dc278381c0de275b805cae0100000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨184,192,328,352,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 12583 :=
  Segment.checked (readColumns 128 0x662fc5a2b816a2cc5acb016b2b05aeaa16b29c5aca516aa8c5a8a116927c5a09d16626c5909a161a6057c9715ba5c5e2e07036d589937db81c0d8282381c0d5285b81c0d2289381c0cf28c381c0cc28f381c0c9292381c0c6294b81c0c2297381c0be299b81c0ba29bb81c0b529e381c0b02a0381c0ab2a2381c0a62a4381c0a22a6381c09f2a8381c09d2a9b81c09b2abb81c09a2ad381c0992aeb81c0992b0381c0992b1381c09a2b2b81c09b2b3b81c09d2b4b81c0a02b5b81c0a22b6b81c0a52b7381c0a72b8381c0aa2b8b81c0ad2b9b81c0b02ba381c0b32bab81c0b52bb381c0b82bb381c0bb2bbb81c0be2bc381c0c12bc381c0c52bc381c0c82bc381c0cb2bc381c0ce2bc381c0d22bc381c0d52bc381c0d82bbb81c0dc2bb3806ece61babb86e8f71b93fdc6e070354ee30673b81c0cb3b7c2dd6e070310edb0f77381c0be3b5c4de4e0702e4ed3167ab81c0b53b3465f0e0702c8ec91c7db81c0ae3b0c7dfce0702acebd2380b81c0a93adc9a06e070298eaf2a82b81c0a43a94ba0ee070288e9b3484b81c0a0385381c09f286381c09d286b81c09c286b81c09b287381c09a287b81c099287b81c098287b81c098287b81c098287b81c098287b81c099287381c09a287381c0a0286b81c0a5286b81c0a9286381c0ac285b81c0af285b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 14390 :=
  Segment.checked (readColumns 128 0x86381c0b6285381c0b8283b81c0b9282b81c0bb281b81c0bd280b81c0bf27fb81c0c2449fcdfce070311247537e381c0c74c1c0df4e0703253a6c37cb81c0cc511a0df0e0703394c6537b381c0d155188deae07034d5c5f379b81c0d559170de2e0703616e5a377381c0da5e160dd4e07037584563649505a45216c9445be50171381c04f272381c04e273381c04d274b81c04c275b81c04c276b81c04b278381c04b279381c04b27a381c04b27bb81c04b27cb81c04b27db81c04c27eb81c04d27fb81c04d281381c04e282381c04f283381c050284381c052285381c053286381c055287381c056288381c058289381c05a289b81c05d28a381c05f28a381c06228ab81c06528ab81c06828ab81c06b28ab81c06e28a381c07128a381c075289381c078288b81c07c287b81c080286b81c084285381c088283b81c08d282381c09229ccbe02e07025ce81287eb81c09c3a1c8df4e070288e8d1f7bb81c0a83a446de6e0702b8e951778381c0b63a6449d8e0702f8e9b0c74381c0c93a7415c0da2a73f469cf61a73bc69ce91a739069ae01a6b81c0dd2a6381c0db2a6381c0d82a5b81c0d62a5381c0d42a4b81c0d22a4381c0cf2a3b81c0ce2a3381c0cc2a2b81c0ca2a2381c0c82a1b81c0c72a0b81c0c62a0381c0c429f381c0c329eb81c0c229db81c0c129cb81c0c029bb81c0bf29ab81c0bf299b81c0bf298b81c0bf297381c0bf296381c0bf294b81c0bf293b81c0c0292381c0c0290b81c0c128f381c0c228e381c0c328cb81c0c428b381c0c5289b81c0c7287b81c0c9286381c0ca284b81c0cc283381c0cf281381c0d127fb81c0d427db81c0d627c381c0d827a381c0db277b81c0dd2753805c8e010000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨184,192,328,352,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 12314 :=
  Segment.checked (readColumns 128 0x652e859ab51672c459eae167aac59ca9166a9c598a5164a8c58ca116128057a9e15c2745629d178b81c0db27e381c0d7282b81c0d5286381c0d2289b81c0cf28cb81c0cd28fb81c0ca292b81c0c7295381c0c4297b81c0c029a381c0bc29cb81c0b829eb81c0b42a1381c0b02a3381c0ac2a5381c0a72a7381c0a42a8b81c0a12aab81c09f2ac381c09d2adb81c09c2af381c09c2b0b81c09b2b2381c09c2b3381c09d2b4b81c09f2b5b81c0a22b6b81c0a42b7b81c0a72b8381c0a92b9381c0ac2b9b81c0ae2bab81c0b12bb381c0b42bbb81c0b72bc381c0ba2bc381c0bd2bcb81c0c02bcb81c0c32bd381c0c62bd381c0c92bd381c0cc2bd381c0cf2bd381c0d32bd381c0d62bcb81c0d92bcb81c0dd2bc3846eee71bb3bc6eaf81ba401c6e070350ee50774381c0ca3b8c31d6e07030cedf1177b81c0be3b6c55e4e0702e4ed5187ab81c0b53b4471f0e0702c4ecb1f7db81c0ae3b1c89fce0702acebf2680b81c0a83ae4a606e070298eb12d82b81c0a33a9cca0ee070284e9b3884b81c0a0385b81c09e286381c09d286b81c09b287381c09a287b81c099288381c098288381c097288b81c097288b81c097288b81c098288b81c098288381c09a287b81c09f287b81c0a4287381c0a8287381c0ab286b81c0ad286381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 14274 :=
  Segment.checked (readColumns 128 0x21ce0702d4a16e0702d8a12e0702e0a0ce0702e8a08e0702f0a04e0702f8a00e070301147937fb81c0c3491c8dfae0703192e6d37db81c0c84e1a0df4e07032d406537c381c0cd52988deee070341525f37ab81c0d256970de8e0703556259378b81c0d75b15cddce0703697655375381c0dc6094cd90511689405b04e16f1345c04c172381c04b273381c04a274381c04a275381c049276b81c049277b81c048278b81c048279b81c04827b381c04927c381c04927d381c04927e381c04a27f381c04b280381c04c281381c04d282381c04e283381c04f284381c051285381c053286381c054287381c056287b81c058288381c05b288b81c05d289381c060289381c063289381c066289381c069289381c06c288b81c070288381c073287b81c077287381c07b286381c07f285381c083284381c087282b81c08c281b81c090280381c09529b4d1fae07026ce7f297d381c0a03a1c91eee07029ce8d1f79b81c0ad3a4469e0e0702d4e951476381c0bd3a5c39d0e070320e990770368a98ff1a63e4698f21a63b0698e71a638c696e01a5b81c0dd2a5381c0db2a5381c0d82a4b81c0d62a4381c0d42a3b81c0d22a3381c0d02a2b81c0ce2a2381c0cd2a1b81c0cb2a1381c0ca2a0b81c0c829fb81c0c729f381c0c629e381c0c529d381c0c429cb81c0c329bb81c0c229ab81c0c1299b81c0c1298381c0c1297381c0c1296381c0c1294b81c0c1293b81c0c2292381c0c2290b81c0c328f381c0c428e381c0c528cb81c0c628b381c0c7289b81c0c8288381c0ca286b81c0cc284b81c0ce283381c0d0281b81c0d227fb81c0d427e381c0d727c381c0d927a381c0db277b81c0dd2753805c8e010000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨176,192,256,352,73728,81920⟩ := (cutB 304 (cutB 280 (cutA 184 b0_ok b1_ok) (cutA 184 (cutF 77824 b2_ok b3_ok) (cutF 77824 b4_ok b5_ok))) (cutB 328 (cutA 184 (cutF 77824 b6_ok b7_ok) (cutF 77824 b8_ok b9_ok)) (cutA 184 (cutF 77824 b10_ok b11_ok) (cutF 77824 b12_ok b13_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
