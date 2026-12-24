import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨176,184,160,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13205 :=
  Segment.checked (readColumns 128 0x232e070300a32e0702f4a32e0702e8a32e0702dca32e0702d0a32e0702c4a30e0702b8a30e0702aca2ee0702a4a2ee070298a2ce070290a2ce070284a2ae07027ca28e070274a26e07026ca26e070264a24e07025ca20e070254a1ee07024ca1ce070248a18e070244a14e07023ca12e070238a0ee070234a0ae070230a06e07022ca00e07022c9fae0702289f6e0702289f0e0702289eae0702289e4e0702289dee0702289d8e0702289d2e07022c9cce07022c9c6e0702309c08d16e2385ae8f1682405909216024c56e96176b81c0dd27c381c0d9280b81c0d7284381c0d4287381c0d228a381c0d128cb81c0cf28f381c0ce291381c0cd293b81c0cc295b81c0cc297381c0cb299381c0cb29b381c0cb29cb81c0cb29e381c0cc29fb81c0cc2a1381c0cd2a2b81c0cd2a3b81c0ce2a5381c0cf2a6381c0d02a7381c0d12a8381c0d22a9381c0d32aa381c0d42aab81c0d62aab81c0d72ab381c0d82ab381c0d92ab381c0da2ab381c0dc2ab381c0dd2ab381c0de2aab806a8e01a9b886a4e71a83b069cf01a63d8692fd1a2c106830b4ea4ca771552230a5d2453a2095285155208556801559f85547d173b81c0dc519f4ddce07035d387e379381c0d54aa00dece07034d188437cb81c0d127e381c0d0280381c0ce281b81c0cc283381c0cb284b81c0c9286381c0c7288381c0c5289b81c0c228bb81c0c028d381c0bd28f381c0ba291b81c0b6294381c0b3296b81c0af299381c0aa29c381c0a529f381c09f2a1b81c09a2a4b81c0942a7381c0902a9b81c08e2ab381c08f2ad381c08f2aeb81c08f2b0381c0902b1b81c0912b3381c0922b4b81c0932) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12903 :=
  Segment.checked (readColumns 128 0x96381c054295381c052294381c050292b81c04d291b81c04b290b81c04928f381c04728db81c04528c381c04328ab81c09148908e22e0702412040386b81c090480fce12e07023d1e3d382381c0b75ba391c3c47fb81c0b75ba391c3b47c381c0d1658e8de2e07036994393723819c3926b8e05c4e0700e09d0e0700e09dae0700e09e2e0700e09ece0700e09f4e0700e09fce0700e4a02e0700e8a08e0700e8a0ee0700eca14e0700f0a18e0700f8a1ce0700fca20e070104a22e070108a26e070110a28e070118a2ae070120a2ae070128a2ce070130a2ce070138a2ce070144a2ae07014ca28e070158a26e070164a24e070170a1ee07017ca1ae07018ca16e070198a12e0701a8a0ce0701b8a08e0701c8a04e0701d8a00e0701e89fce0701fc9f8e0702109f4e0702209f0e0702349eee0702489eae07025c9e8e0702709e6e0702849e2e07029c9e0e0702b09dee0702c89dce0702dc9dae0702f49d6e0703109d2e0703309c8e07035c80000000000000000000000000000001a2c116dae85c0b6171b81c0b4273381c0b3274381c0b3275381c0b3276381c0b3277381c0b4277b81c0b5278b81c0b7279381c0b8279b81c0ba279b81c0bd279b81c0c0279b81c0c3278b81c0c7283bedd8e07032ce1cf673381c0d13893c5c0d828a3a862ae018b381c0d928bb81c0d428c381c0cf28c381c0cb28cb81c0c728cb81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨176,184,160,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13133 :=
  Segment.checked (readColumns 128 0x8ab81c0c128ab81c0be28ab81c0bb28ab81c0b828ab81c0b528a381c0b228a381c0b0289b81c0ad289b81c0ab289381c0a8289381c0a6288b81c0a3288b81c0a1288381c09f287b81c09d287381c09b286b81c099286381c098285b81c096284b81c095283b81c093283381c092282381c091281381c090280381c08f27f381c08e27db81c08e27cb81c08e27b381c08d279b81c08d278b81c08d277381c08e275b81c08e274381c08f272b81c08f271381c09026fa445b69216b24c5a095164a5c5809915ba70556a3177381c0dc27cb81c0d8281381c0d6284b81c0d4287b81c0d228ab81c0d128db81c0d0290381c0ce292381c0ce294b81c0cd296b81c0cd298b81c0cc29a381c0cc29c381c0cc29db81c0cc29fb81c0cd2a1381c0cd2a2b81c0ce2a4381c0ce2a5381c0cf2a6b81c0d02a7b81c0d12a8b81c0d22a9b81c0d32aab81c0d42abb81c0d52ac381c0d62acb81c0d82ad381c0d92ad381c0da2ad381c0db2ad381c0dc2ad381c0dd2ad381c0de2acb806b0e01abb8c6ace81aabb06a6f11a8bd869cfd4ba50a970350a2ca8f0a52a18a85125420ca751d552049567e1559f05567b1551e455278173b81c0dc511e4ddce070359367a379b81c0d44a1f0deee070349167f37d381c0d027f381c0ce280b81c0cc282381c0cb283b81c0c9285381c0c7287381c0c5288b81c0c328a381c0c028c381c0be28e381c0bb28fb81c0b9292381c0b5294381c0b2296b81c0af299b81c0ab29cb81c0a629fb81c0a22a2b81c09e2a5381c0992a8381c0952aab81c0922acb81c0922ae381c0912afb81c0912b1b81c0922b3381c0922b4b81c0932b6381c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12935 :=
  Segment.checked (readColumns 128 0x256e070148a52e07013ca4ee070134a4ae070128a46e070120a42e070118a3ce070110a36e070245224238c381c09048100e2ae070241203f388b81c08f478f4e1ce0702391c3c384b81c0b75ba351a3a482b81c0b75ba351a3947fb81c0cb65ad96c8c460e15f2e07034d9037378b81c0da640d8dc8e0668d49ac351700d45cee0700d09d8e0700d09e0e0700d09eae0700d49f2e0700d49fae0700d4a00e0700d8a06e0700dca0ce0700e0a10e0700e4a14e0700e8a18e0700f0a1ce0700f4a20e0700fca22e070100a24e070108a24e070110a26e070118a26e070124a26e07012ca24e070134a24e070140a22e07014ca20e070154a1ce070164a18e070170a14e070180a10e07018ca0ce07019ca08e0701aca04e0701bca00e0701cc9fee0701e09fae0701f09f6e0702049f4e0702189f0e07022c9eee0702409ece0702549eae0702689e8e07027c9e6e0702949e4e0702a89e2e0702c09e0e0702d89dee0702f09dae07030c9d4e07032c9cae070358800000000000000000000000000000001aebb16fadc5c4e0702d49cae0702cc9cee0702cc9d2e0702cc9d6e0702cc9d8e0702d09dce0702d49dee0702d89e0e0702e09e2e0702e89e2e0702f09e2e0702fc9e0e0703089dce0703189d4e07032ca12f973381c0d03873cdc0d8288ba8624e0189b81c0d9289b81c0d428a381c0d028a381c0cc28ab81c0c828ab81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨184,192,160,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13182 :=
  Segment.checked (readColumns 128 0x8c381c0c228c381c0bf28c381c0bc28c381c0b928bb81c0b628bb81c0b328bb81c0b028bb81c0ad28bb81c0ab28b381c0a828b381c0a528ab81c0a328ab81c0a128a381c09e289b81c09c289381c09a288b81c098288b81c096287b81c094287381c093286b81c091285b81c090284b81c08e284381c08d283381c08c282381c08b281381c08a280381c08927eb81c08927d381c08927c381c08827ab81c088279381c088277b81c089276381c089274b81c089273381c08a271b81c08a27022c5b68c16b23459e8e163a4057e9115b2505e0e070371469f37db81c0d8281b81c0d6285381c0d4288381c0d228ab81c0d028db81c0cf28fb81c0cd292381c0cc294381c0cb296381c0cb298381c0ca29a381c0ca29bb81c0ca29db81c0ca29f381c0ca2a0b81c0cb2a2381c0cb2a3381c0cc2a4b81c0cd2a5b81c0ce2a7381c0cf2a8381c0d02a9381c0d12aa381c0d22aab81c0d32ab381c0d42abb81c0d62ac381c0d72ac381c0d82acb81c0d92acb81c0db2ac381c0dc2ac381c0dd2abb81c0de2abb806ace01aab906a6e81a8bb469ef21a6be0694fe1a34146830d4d250a771651230a592852a2094e85154208550801531fc5d0e07036d407f377381c0d74c204de4e070351208437b381c0d327cb81c0d127e381c0cf27fb81c0ce281381c0cc282b81c0ca284381c0c9285b81c0c7287381c0c4289381c0c228ab81c0bf28cb81c0bd28eb81c0ba290b81c0b6292b81c0b3295381c0af298381c0aa29b381c0a529e381c09f2a1381c09a2a3b81c0942a6b81c0902a9381c08f2aab81c08f2acb81c08f2ae381c0902afb81c0902b1381c0912b2b81c0922) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12883 :=
  Segment.checked (readColumns 128 0x25ae070160a56e070154a52e07014ca4ee070144a4ae070138a44e070130a40e070128a3ae070120a34e070118a2ee070110a28e0702452242388381c09148904e18e070241203f384381c0b85c23d1e3e481b81c0b85c23d1e3d47f381c0cc662dd6e8e470f15eee070351903b377b81c0dc648e8d9e3916c8e45c6e0700e49d0e0700e09dae0700e09e2e0700e09ece0700e49f4e0700e49fce0700e4a02e0700e8a0ae0700eca0ee0700f0a14e0700f4a18e0700f8a1ce0700fca20e070104a24e070108a26e070110a28e070118a2ae070120a2ce070128a2ce070130a2ee07013ca2ce070144a2ce07014ca2ae070158a28e070164a26e070170a20e07017ca1ce07018ca18e07019ca12e0701a8a0ee0701b8a0ae0701c8a04e0701d8a00e0701ec9fce0701fc9f8e0702109f4e0702249f0e0702349eee0702489eae07025c9e8e0702749e6e0702889e2e07029c9e0e0702b49dee0702c89dce0702e09dae0702f89d6e0703149d0e0703349c4e07036c800000000000000000000000000000001a6c316eaf05c4e0702e49c8e0702dc9cce0702d89d0e0702d89d4e0702d89d8e0702dc9dce0702dc9dee0702e49e2e0702e89e4e0702f09e4e0702fc9e6e0703049e4e0703149e0e070320a0ef875b81c0cd386bd1cae070348e22ef70368a26e718a381c0dd28ab81c0d728b381c0d228b381c0ce28bb81c0ca28bb81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨184,192,160,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13105 :=
  Segment.checked (readColumns 128 0x8a381c0c328a381c0c028a381c0bd289b81c0ba289b81c0b7289b81c0b4289b81c0b1289381c0af289381c0ac289381c0aa288b81c0a7288b81c0a5288381c0a3287b81c0a0287b81c09e287381c09c286b81c09a286381c098285b81c097285381c095284381c094283381c092282b81c091281b81c090280b81c08f27fb81c08e27eb81c08d27db81c08d27c381c08c27b381c08c279b81c08c278381c08c276b81c08c275b81c08c274381c08d272b81c08e271381c08e26f23c5b49016aa4459e9316425057e9615ba64554a0178381c0db27db81c0d8282381c0d5285b81c0d3288b81c0d228bb81c0d028e381c0cf290b81c0ce293381c0cd295381c0cc297381c0cc299381c0cb29b381c0cb29d381c0cb29eb81c0cb2a0381c0cc2a1b81c0cc2a3381c0cd2a4b81c0cd2a6381c0ce2a7381c0cf2a8b81c0d02a9b81c0d12aab81c0d22abb81c0d32acb81c0d42ad381c0d52adb81c0d62adb81c0d82ae381c0d92ae381c0da2ae381c0db2ae381c0dc2ae381c0dd2adb81c0de2adb806b4e11acb946aee91ab3b86a8f31a93e069efe4ba48a970550228a8f0c52218a85145320ca751f53a009507e1541f05507b1531e85d2e0703693e7a377b81c0d64c1f0de6e07034d207e37bb81c0d127d381c0cf27eb81c0ce280381c0cc281b81c0ca283381c0c9284b81c0c7286b81c0c5288381c0c3289b81c0c028b381c0be28d381c0bb28f381c0b8291381c0b5293381c0b2295b81c0ae298b81c0ab29bb81c0a629eb81c0a22a1b81c09d2a4b81c0992a7b81c0942aa381c0922abb81c0922adb81c0912af381c0922b1381c0922b2b81c0922b4381c0932) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12919 :=
  Segment.checked (readColumns 128 0x258e070154a54e07014ca50e070140a4ce070138a48e07012ca44e070124a40e070251284738eb81c09349914e36e070249244338c381c09148904e28e070241203f388b81c08f478f8e1ae0702dd6e8e470f1210e0702dd6e8e470ed208e0702dd6e8d468e91fce07033198b75ba351a3957bb81c0d5630e0ddee07037190373670d85b036171381c035273b81c035276381c035278b81c03527ab81c03527cb81c03627eb81c036280381c037281b81c037283381c038284b81c039285b81c03b286b81c03c287b81c03e288381c03f288b81c041289381c043289b81c045289b81c04728a381c04928a381c04b289b81c04e289b81c050289381c053288b81c056287b81c059286b81c05c285b81c060284b81c064283b81c067282b81c06b281b81c06f280b81c07427fb81c07827eb81c07d27db81c08127d381c08627c381c08b27bb81c09027b381c09527ab81c09a279b81c0a0279381c0a5278b81c0ab278381c0b1277b81c0b7277381c0bd276381c0c4274b81c0cc271381c0da20000000000000000000000000000000006caf85c0ba171b81c0b7272b81c0b6273b81c0b6274b81c0b6275b81c0b6276b81c0b7277381c0b8277b81c0ba278381c0bc278b81c0be278b81c0c1278381c0c4277381c0c8275381c0cd284bd9cae070348e1af070368a20e8188b81c0de288b81c0d8289381c0d3289b81c0cf289b81c0cb28a381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨176,184,160,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13051 :=
  Segment.checked (readColumns 128 0x88b81c0c2288b81c0bf288b81c0bc288b81c0b9288381c0b7288381c0b4287b81c0b1287b81c0af287b81c0ac287381c0aa286b81c0a8286b81c0a6286381c0a4285b81c0a2285381c0a0284b81c09e284381c09c283b81c09a283381c099282381c097281b81c096280b81c09527fb81c09427eb81c09327db81c09227cb81c09227bb81c09227a381c091278b81c091277b81c091276381c092274b81c092273381c093271b81c0932702505ba9516ca5c5a898167a685909c15fa80566a610077381c0dc27d381c0d8281b81c0d5285381c0d3288b81c0d228bb81c0d028e381c0cf290b81c0cf293381c0ce295b81c0cd297b81c0cd299b81c0cd29bb81c0cd29d381c0cd29f381c0cd2a0b81c0ce2a2381c0ce2a4381c0cf2a5381c0cf2a6b81c0d02a8381c0d12a9381c0d22aa381c0d32ab381c0d42ac381c0d52ad381c0d62adb81c0d72ae381c0d82aeb81c0d92aeb81c0da2af381c0db2af381c0dc2af381c0dd2aeb81c0de2aeb806b8e01adb906b4e81acbb46aef21aabdd3e882a9bf546842a840d4c812a6429527e2a4445547c2a1469567a29bc9d56782559dc556761551d454e74173b81c0db509d0ddee070359327637a381c0d3491dcdf0e070341167b37e381c0ce27fb81c0cc281381c0cb282b81c0c9284b81c0c7286381c0c5287b81c0c3289381c0c128b381c0bf28cb81c0bc28eb81c0ba290b81c0b7292b81c0b4294b81c0b1297381c0ae29a381c0ab29d381c0a72a0381c0a32a3381c0a02a6381c09c2a9381c0982abb81c0962adb81c0942af381c0942b1381c0932b2b81c0932b4381c0932b5b81c0942b7381c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12998 :=
  Segment.checked (readColumns 128 0x95381c04f294b81c04c293b81c04a292b81c047291b81c045290381c0924910ce3ce070245224138db81c090480fce30e07023d1e3d38ab81c08e470ece24e0702351a3a387381c0b65b2311838485381c0b65b2311837482b81c0b65b22d163647fb81c0cb65ad96c8b458d55f2e07034d8c34378b81c0da638ccdc8e0660c89aa321700c45cce0700c49d6e0700c49dee0700c49e8e0700c49f0e0700c89f8e0700c89fee0700cca04e0700d0a08e0700d4a0ee0700d8a12e0700dca16e0700e0a18e0700e8a1ce0700eca1ee0700f4a20e0700fca20e070104a20e07010ca20e070114a20e070120a20e070128a1ee070134a1ce07013ca1ae070148a18e070158a14e070164a10e070174a0ce070180a08e070190a06e0701a0a02e0701b09fee0701c49fce0701d49f8e0701e89f6e0701f89f4e07020c9f2e0702209f0e0702349eee07024c9ece0702609eae0702749e8e07028c9e6e0702a49e4e0702b89e2e0702d09e0e0702ec9dce0703089d6e0703289cae070358800000000000000000000000000000001a4be16dae05c0b5171b81c0b3273381c0b3274381c0b2275381c0b3275b81c0b3276b81c0b4277381c0b6277b81c0b7278381c0b9278381c0bc278381c0bf277b81c0c2276b81c0c6274b81c0cb272b81c0d02853d1c0d82873ac61ee0187b81c0da288381c0d5288381c0d1288b81c0cd288b81c0c9288b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨176,184,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 12989 :=
  Segment.checked (readColumns 128 0x87381c0c3286b81c0c0286b81c0be286381c0bb286381c0b8286381c0b6285b81c0b3285b81c0b1285381c0ae284b81c0ac284b81c0aa284381c0a8283b81c0a6283381c0a4282b81c0a2282381c0a1281b81c09f281381c09d280b81c09c27fb81c09b27f381c09a27e381c09927d381c09827c381c09727b381c09627a381c096278b81c095277b81c095276381c096274b81c096273b81c096272381c0972702605bc9916d2685ac9c168a78598a0162290572aa1000077381c0db27db81c0d7282381c0d4285b81c0d3289381c0d128c381c0d028f381c0cf291b81c0ce294381c0ce296381c0cd298b81c0cd29ab81c0cd29cb81c0cd29eb81c0ce2a0381c0ce2a2381c0ce2a3b81c0cf2a5381c0d02a6b81c0d02a8381c0d12a9b81c0d22aab81c0d32abb81c0d42ad381c0d52ae381c0d62aeb81c0d72afb81c0d82b0381c0d92b0381c0da2b0b81c0db2b0b81c0db2b0b81c0dc2b0b81c0dd2b0b81c0de2b0b806c0e11afb946bce91aebb53a862adbc944812acbdd4a7e2abbf5507c2aa40d54792a8c2556782a6c4158762a446158742a0c8958732559c8554711549c054c6f174381c0db4f9c0de0e070355307137ab81c0d1489ccdf2e07033d127637eb81c0cd280381c0cb282381c0c9283b81c0c7285381c0c5286b81c0c3288381c0c128a381c0bf28bb81c0bd28d381c0bb28f381c0b8291381c0b6293381c0b3295381c0b0297b81c0ad29ab81c0aa29db81c0a72a0b81c0a42a3b81c0a02a7381c09d2a9b81c09a2acb81c0982aeb81c0962b0b81c0962b2381c0952b4381c0952b5b81c0952b7381c0952b8b81c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13077 :=
  Segment.checked (readColumns 128 0x252e070130a50e070128a4ce07011ca48e07024d2645391381c09148908e40e070241204038f381c08f478f8e36e0702391c3c38c381c08d468e8e2ae0702311838389381c08c460dce1ce0702d96c8b458d5214e0702d56a8a450d120ae07032d96b55aa291433580381c0c9638c8df2e0703518831378b81c0da630c0dc8e0658bc9a82e1700b85cae0700b89d4e0700b89dee0700b89e6e0700b89eee0700b89f6e0700bc9fce0700bca02e0700c0a06e0700c4a0ce0700c8a10e0700d0a12e0700d4a16e0700d8a18e0700e0a1ae0700e8a1ce0700f0a1ce0700f8a1ce070100a1ce070108a1ce070114a1ae07011ca1ae070128a18e070130a16e07013ca12e07014ca10e070158a0ce070168a08e070174a06e070184a02e070194a00e0701a89fee0701b89fae0701c89f8e0701dc9f6e0701f09f4e0702049f2e0702189f0e07022c9f0e0702449eee0702589ece0702709ece0702849eae07029c9e8e0702b49e6e0702cc9e4e0702e49e0e0703009dae0703249cce07035480000000000000000000000000000000196c216c2e45beb5171381c0b4272381c0b2273b81c0b2274b81c0b2275381c0b3276381c0b4276b81c0b5277381c0b7277b81c0b9277b81c0bb277b81c0be277381c0c2276381c0c6274b81c0ca272b81c0d02833d9c0d82853b0616e0186381c0db286381c0d6286b81c0d2286b81c0ce286b81c0ca287381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨184,192,160,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13041 :=
  Segment.checked (readColumns 128 0x88381c0c4288381c0c1288381c0be287b81c0bb287b81c0b8287b81c0b6287b81c0b3287381c0b0287381c0ae286b81c0ab286b81c0a9286381c0a7286381c0a5285b81c0a3285381c0a0284b81c09f284381c09d283b81c09b283381c099282b81c098281b81c096281381c095280381c09427f381c09327e381c09227db81c09127cb81c09027b381c09027a381c090278b81c090277381c090276381c090274b81c090273381c091271b81c0912702485b89316c2545a89616726058e9a15fa74568a110078b81c0db27e381c0d7282b81c0d5286381c0d3289381c0d128c381c0d028f381c0cf291b81c0ce294381c0cd296381c0cc298381c0cc29a381c0cc29c381c0cc29e381c0cc2a0381c0cc2a1b81c0cd2a3381c0cd2a4b81c0ce2a6381c0ce2a7b81c0cf2a8b81c0d02aa381c0d12ab381c0d22ac381c0d32ad381c0d42ae381c0d52aeb81c0d62af381c0d72afb81c0d82afb81c0d92b0381c0da2b0381c0db2b0381c0dc2b0381c0dd2afb81c0de2afb806bce21aeb986b8ea1ad3bc6b0f34b23caacf94f21caa8ff5120caa10552a00a9b0c539f8a9113541eca851c549e8a6d2b549e0950771541d454a75174b81c0d94f1d8de0e0703552e7737a381c0d2481e4df0e0703410e7e37db81c0ce27fb81c0cc281381c0ca282b81c0c8284381c0c7285b81c0c5287381c0c3288b81c0c128a381c0be28c381c0bc28db81c0ba28fb81c0b7291b81c0b4293b81c0b1296381c0ae298b81c0aa29bb81c0a729f381c0a32a2381c09f2a5381c09b2a8381c0982ab381c0952ad381c0942aeb81c0942b0b81c0932b2381c0932b3b81c0942b5381c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12981 :=
  Segment.checked (readColumns 128 0x95b81c053294b81c050294381c04d293381c04b292381c0944a120e44e07024d2646390381c09249110e3ae070245224238db81c09048100e30e07023d1e3e38a381c08e470f0e22e0702391c3b386b81c0b75ba351a39484b81c0b65b2311838482381c0cb65ad96c8c460dd5fce0703358a3537c381c0d5620d0ddee0703718e343668cc5ae321700c85cce0700c89d6e0700c89e0e0700c89e8e0700c89f0e0700c89f8e0700cc9fee0700cca04e0700d0a0ae0700d4a0ee0700d8a12e0700dca16e0700e4a1ae0700e8a1ce0700f0a1ee0700f8a20e0700fca22e070104a22e070110a22e070118a22e070120a22e07012ca20e070134a1ee070140a1ce07014ca18e070158a14e070164a12e070174a0ee070184a0ae070190a06e0701a0a02e0701b4a00e0701c49fce0701d49fae0701e89f6e0701fc9f4e0702109f2e0702249f0e0702389ece07024c9eae0702609eae0702789e8e07028c9e6e0702a49e4e0702bc9e2e0702d49e0e0702f09dce07030c9d4e07032c9c4e0703688000000000000000000000000000000001a8c016eae85c0b8172381c0b6273381c0b6274381c0b6275381c0b6275b81c0b7276b81c0b8277381c0ba277b81c0bc277b81c0be277b81c0c1277381c0c4276381c0c8274b81c0cc281be9cae070348e14f270368a1ae9186b81c0de287381c0d8287381c0d4287b81c0cf287b81c0cb288381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨184,192,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12991 :=
  Segment.checked (readColumns 128 0x218e070314a18e070308a18e0702fca16e0702f0a16e0702e8a16e0702dca14e0702d4a14e0702c8a12e0702c0a12e0702b4a10e0702aca10e0702a4a0ee07029ca0ce070294a0ae07028ca08e070284a06e07027ca04e070278a02e070270a00e07026c9fce0702649fae0702609f6e07025c9f2e0702589eee0702589eae0702549e8e0702509e2e0702509dee0702509d8e0702509d2e0702509cce0702509c8e0702549c09616ea5c5b49816b2645a29b165a7858aa115da9840001e4e0703689fae070358a0ce070350a1ae070348a28e070344a34e07033ca3ee070338a4ae070338a52e070334a5ce070334a64e070330a6ee070330a76e070330a7ce070334a84e070334a8ae070334a92e070338a98e070338a9ee07033caa4e070340aa8e070344aaee070348ab2e07034cab6e07034cabae070350abee070354ac0e07035cac2e070360ac4e070364ac6e070368ac6e07036cac6e070370ac8e070374ac6e070378ac6e01b1b806c4e21b0b9c6c0eb4b22cabcef4ea10abaf450a00ab6f9521f4ab0ff539ecaab05541e4aa50b549dca9d12551d4a931a551d0a8325549cc950721539c454870175381c0d94e9c4de2e0703512c7237ab81c0d1479d4df2e0703390e7837eb81c0cc280381c0ca281b81c0c9283381c0c7284b81c0c5286381c0c3287b81c0c1289b81c0bf28b381c0bd28cb81c0ba28e381c0b8290381c0b5292381c0b3294381c0b0296b81c0ad299381c0aa29c381c0a629f381c0a32a2b81c0a02a6381c09d2a9381c0992ac381c0972ae381c0962afb81c0952b1b81c0952b3381c0952b5381c0952b6b81c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13061 :=
  Segment.checked (readColumns 128 0x95381c050294b81c04d293b81c04b293381c0944a120e48e07024d2646391381c0924910ce40e070245224138eb81c090480fce36e07023d1e3d38c381c08e470ece28e0702351a39388b81c0b65b2311838486b81c0b65b22d1636484b81c0b65b22d1635482381c0cb65ad56a8a450cd5fce070339843237c381c0d6618c4ddee0703718c303660c05ac2f1700bc5cce0700bc9d4e0700b89dee0700b89e6e0700bc9eee0700bc9f6e0700bc9fce0700c0a02e0700c4a08e0700c8a0ce0700cca10e0700d0a14e0700d4a16e0700dca18e0700e4a1ae0700e8a1ce0700f0a1ee0700f8a1ee070100a1ee07010ca1ce070114a1ce07011ca1ae070128a18e070134a16e070140a14e07014ca10e070158a0ee070168a0ae070178a06e070188a04e070198a00e0701a89fee0701b89fce0701cc9f8e0701dc9f6e0701f09f4e0702049f2e0702189f0e0702309eee0702449eee0702589ece0702709eae0702889e8e07029c9e8e0702b49e6e0702d09e2e0702e89dee0703089d6e07032c9c4e07036880000000000000000000000000000000019cc416d2ec5c0b8171b81c0b6272b81c0b6273b81c0b5274b81c0b6275381c0b6276381c0b8276b81c0b9277381c0bb277381c0bd277381c0c0276b81c0c3275b81c0c7274381c0cc272381c0d22833cdc0da2853a4614e0185b81c0d9285b81c0d4285b81c0d0286381c0cc286381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨176,192,160,192,73728,98304⟩ := (cutF 86016 (cutA 184 (cutF 79872 b0_ok b1_ok) (cutF 79872 b2_ok b3_ok)) (cutA 184 (cutF 92160 b4_ok b5_ok) (cutF 92160 b6_ok b7_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
