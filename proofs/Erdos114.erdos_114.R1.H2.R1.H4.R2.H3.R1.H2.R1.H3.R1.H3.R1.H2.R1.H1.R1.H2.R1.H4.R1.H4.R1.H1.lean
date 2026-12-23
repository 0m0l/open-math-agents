import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
def b0 : Box := ⟨112,120,256,276,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14186 :=
  Segment.checked (readColumns 128 0x20ae070304a0ae0702fca0ae0702f0a0ce0702e8a0ce0702dca0ce0702d4a0ce0702c8a0ce0702c0a0ae0702b4a0ae0702aca0ae0702a4a08e07029ca08e070294a06e07028ca04e070284a02e07027ca00e0702789fce0702709fae07026c9f8e0702689f4e0702609f0e07025c9eee0702589eae0702549e6e0702509e2e0702509dce07024c9d8e0702489d4e0702489cee0702449c8e0702449c09016f2405b290169a44596911622445789217a381c0db59254dfee07035d5299383b81c0d4287b81c0d128ab81c0ce28db81c0cb290381c0c8292b81c0c5295381c0c3297b81c0c0299b81c0be29bb81c0bd29db81c0bb29f381c0ba2a1381c0ba2a2b81c0b92a4381c0b92a5b81c0b92a7381c0b92a8381c0ba2a9b81c0ba2aab81c0bb2abb81c0bc2acb81c0bd2adb81c0bf2aeb81c0c02af381c0c22afb81c0c42b0381c0c62b0381c0c92b0b81c0cb2b0b81c0cd2b1381c0cf2b1381c0d12b1381c0d32b0b81c0d62b0b81c0d82b0381c0da2afb81c0dd2af3806bae31ae39c6b4ec1ac3c46acf61aa3ec6a3011a741c6950e1a345467d1f175381c0d3277b81c0cc27a381c0c827bb81c0c527d381c0c327f381c0c1280b81c0bf282381c0be283b81c0bd285381c0bc286381c0bb287b81c0bb289381c0ba28ab81c0ba28cb81c0b928e381c0b8290381c0b8292b81c0b7295381c0b7298381c0b629c381c0b529fb81c0b42a3381c0b32a6381c0b22a8b81c0b02ab381c0af2ad381c0ae2aeb81c0ad2b0b81c0ac2b2381c0ac2b3b81c0ab2b5381c0aa2b6b81c0aa2b7b81c0a92b9381c0a92bab81c0a92bbb81c0aa2bcb81c0aa2bdb81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13198 :=
  Segment.checked (readColumns 128 0x226e07010ca22e070104a1ee0700fca1ae0700f4a14e0702391c3c383381c08d468e8e06e0702351a3937f381c0b65b231183847cb81c0b65b2311837479b81c0d66b32d96b65b22d1636675b81c0dd678d4da8341700cc5cce0700cc9d6e0700cc9e0e0700cc9eae0700cc9f2e0700cc9fae0700cca02e0700d0a08e0700d0a10e0700d4a16e0700d8a1ce0700dca22e0700e0a28e0700e4a2ee0700e8a34e0700f0a3ae0700f4a3ee0700fca44e070104a48e07010ca4ce070114a4ee07011ca50e070124a50e070130a52e07013ca52e070144a50e070154a4ce070160a48e07016ca44e070178a3ee070188a38e070198a32e0701a8a2ae0701b8a24e0701c8a1ee0701d8a18e0701eca12e070200a0ce070210a06e070224a02e0702389fce0702509f8e0702649f2e07027c9eee0702949eae0702ac9e4e0702c89e0e0702e4a752576b81c0c139ec71d2e07032ce7d1319f43467b0919e4146770219d3fc670fd19bbec66cf919a3e0664f7198bd865ef5196bd4656f5194bd464ef5192bd4646f61903dc63af818d3e462efb189bf461f0010000000000067af85b0b916f2dc5c0b61702d85c4e0702dc9c6e0702e09c6e0702e49c8e0702ec9c8e0702f49c8e0703009c8e0703109c8e0703209c6e0703309c4e0703489c0dd100078ba05ece017cb81c0dd27e381c0da27eb81c0d727fb81c0d4280381c0d0280b81c0cd281b81c0ca281b81c0c7282381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨112,120,256,276,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14011 :=
  Segment.checked (readColumns 128 0x80b81c0c4280b81c0c2280b81c0bf280b81c0bc280b81c0ba281381c0b7281381c0b5281381c0b3280b81c0b0280b81c0ae280b81c0ac280b81c0aa280381c0a827fb81c0a627f381c0a427eb81c0a227e381c0a127db81c09f27d381c09e27c381c09d27bb81c09b27ab81c09a279b81c099278b81c098277b81c098276b81c097275b81c096274b81c095273b81c095272381c094271381c09426fa505b69416b25059e941642545809515c25c5e8e07036d5a9b37fb81c0d7284381c0d4287b81c0d128b381c0ce28e381c0cb290b81c0c9293381c0c6295b81c0c4298381c0c229a381c0c029c381c0bf29e381c0bd2a0381c0bc2a1b81c0bc2a3381c0bb2a5381c0bb2a6381c0bb2a7b81c0bb2a9381c0bc2aa381c0bc2abb81c0bd2acb81c0be2adb81c0bf2aeb81c0c02af381c0c22b0381c0c42b0b81c0c62b1381c0c82b1381c0ca2b1b81c0cc2b1b81c0ce2b1b81c0d02b2381c0d22b1b81c0d42b1b81c0d62b1b81c0d92b1381c0db2b0b81c0de2b03806bee41af3a46b8ed1ad3c86b0f71ab3f46a7031a84246990f1a3c5868121175381c0d3278381c0cc27ab81c0c727c381c0c427e381c0c227fb81c0c0281381c0be282b81c0bd284381c0bb285b81c0ba287381c0ba288b81c0b928a381c0b828bb81c0b828d381c0b728f381c0b6291381c0b6293381c0b5295b81c0b5299381c0b429cb81c0b32a0b81c0b22a4381c0b22a7381c0b12a9b81c0af2ac381c0af2ae381c0ae2afb81c0ad2b1b81c0ac2b3381c0ac2b4b81c0ab2b6381c0aa2b7b81c0aa2b9381c0aa2ba381c0aa2bbb81c0aa2bcb81c0aa2be381c0ab2bf381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12988 :=
  Segment.checked (readColumns 128 0x226e070100a22e0700f8a1ee0700f4a1ae0702391c3b385381c08d468e4e0ce0702311838381b81c08c460dcdfce0702d96c8b458d51f2e07032d96b55aa291434579b81c0d66b32d96b55aa291433675b81c0dd678c8da8321700c45cce0700c49d6e0700c09e0e0700c09e8e0700c09f0e0700c49f8e0700c4a00e0700c4a08e0700c8a0ee0700c8a14e0700cca1ce0700d0a22e0700d4a28e0700dca2ce0700e0a32e0700e4a38e0700eca3ce0700f4a42e0700f8a46e070100a48e07010ca4ae070114a4ce07011ca4ce070128a4ce070134a4ce07013ca4ae07014ca46e070158a42e070164a3ce070174a38e070180a32e070190a2ce0701a0a26e0701b0a20e0701c0a1ce0701d4a16e0701e4a10e0701f8a0ce07020ca06e070220a02e0702349fce0702489f8e0702609f4e0702789f0e0702909ece0702a89e6e0702c49e2e0702e09dce070300a732174b81c0cb39dc5c6791119dc346750a19cc1c66f0419b40866b00199bf8664fd1983f065efb196be8656fa194be464ef9192be8646fa190be863cfb18dbf0630fe18ac0062302100000000000067af45b0b816ead85c0b51702d45c4e0702d89c4e0702dc9c6e0702e09c6e0702e89c8e0702f49c8e0703009c8e07030c9c6e07031c9c6e0703309c4e0703489c0dd1000077b985e8e017bb81c0dd27cb81c0da27d381c0d627e381c0d327eb81c0d027f381c0cd27fb81c0ca280381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨112,120,276,296,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13170 :=
  Segment.checked (readColumns 128 0x1e6e0703389e8e07032c9eae0703209ece0703149eee0703089f0e0703009f0e0702f49f2e0702e89f2e0702e09f2e0702d49f4e0702cc9f4e0702c09f2e0702b89f2e0702b09f0e0702a89f0e0702a49eee07029c9ece0702949eae07028c9e8e0702889e6e0702849e4e07027c9e0e0702789dee0702749dae0702709d6e07026c9d2e07026c9cee0702689cae0702649c6e0702649c09916ea605b49816a26059a9816226057a9815a2645e6e07036c9fce070360a0ce070350a1ce070344a28e070338a34e07032ca40e070320a4ae070318a54e07030ca5ee070300a66e0702f8a6ee0702f0a76e0702eca7ee0702e4a86e0702e0a8ce0702dca92e0702dca98e0702dca9ee0702dcaa4e0702dcaaae0702dcaaee0702e0ab2e0702e4ab6e0702e8abae0702ecabee0702f4ac2e0702fcac4e070304ac6e07030cac8e070314ac8e07031cacae070324acae07032cacae070334acae070340acae070348acae070350acae07035cac8e070364ac6e070370ac4e01b0b886c0e71af3ac6b8f11ad3dc6b0fd1aac106a50b1a74486931b19fca9d0e070350dd8e0703349e0e0703249e6e0703149eae07030c9f0e0703009f4e0702f89fae0702f49fee0702f0a04e0702eca08e0702e8a0ee0702e4a12e0702e4a16e0702e4a1ce0702e0a20e0702e0a24e0702e0a28e0702e0a2ce0702e4a32e0702e4a38e0702e4a40e0702e0a4ce0702e0a5ee0702e0a7ce0702dca91148a381c0b73a745e2ee0702dcea6e0702d8aaee0702d8ab8e0702d4abee0702d0ac6e0702d0acce0702ccad4e0702ccadb2693381c0b23b7c9e4ee0702c8ee52994b81c0b23bacaa54e0702c8eef2b95b81c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13006 :=
  Segment.checked (readColumns 128 0x21ae0702512847386381c09349914e14e07010ca10e0702452241383381c090480fce06e07023d1e3e380381c0b75ba391c3c47e381c0b75ba391c3b47c381c0cc662dd6e8d468e55e4e0703559a38375b81c0dd670dcda63616f8d85cae0700d49d4e0700d49dce0700d49e6e0700d49eee0700d49f4e0700d49fce0700d4a02e0700d8a08e0700d8a0ee0700dca14e0700e0a1ae0700e4a20e0700e8a24e0700eca2ae0700f0a2ee0700f8a32e070100a36e070104a3ae07010ca3ee070114a42e070120a44e070128a48e070130a4ae07013ca4ae070148a48e070154a44e070160a40e07016ca3ce07017ca38e070188a32e070198a2ce0701a8a26e0701b8a20e0701c8a1ce0701dca16e0701eca10e070200a0ae070214a04e070228a00e07023c9fae0702549f6e0702689f0e0702809ece0702989e6e0702b09e2e0702cc9dce0702e89d6e07030ca772474381c0cd39fc646811219fc3467d0819f40c67aff19e3ec676f819d3d4672f319c3c466ef019b3b8668ed199bb0664eb1983a865cea196ba4656e9194ba4650e91933a4648e91913a463eea18eba8634eb18bbb0628ed188bb861cef185bc460ef21813d4400001a2c516db005c0bf1702fc5c0c11703085c0c5171381c0c7271381c0cb271381c0cf271381c0d427037440000000001cee0176381c0da277b81c0d6278b81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨120,128,256,276,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14171 :=
  Segment.checked (readColumns 128 0x81381c0c4281b81c0c1281b81c0be281b81c0bc281b81c0b9282381c0b7282381c0b4282381c0b2282381c0af282381c0ad281b81c0ab281b81c0a8281b81c0a6281381c0a4280b81c0a2280381c0a127fb81c09f27f381c09d27eb81c09c27e381c09a27d381c09927cb81c09827bb81c09727ab81c096279b81c095278b81c094277b81c093276b81c092275b81c092274381c091273381c090271b81c0902702405b88f16c23c5a290164a4058490173381749127bb81c0da58250e02e0703594e99384b81c0d3288381c0d028bb81c0cd28e381c0ca291381c0c7293b81c0c4296381c0c2298381c0bf29a381c0bd29c381c0bc29e381c0ba2a0381c0b92a1b81c0b82a3381c0b82a5381c0b82a6b81c0b82a7b81c0b82a9381c0b82aa381c0b92abb81c0ba2acb81c0bb2adb81c0bc2aeb81c0bd2af381c0bf2b0381c0c12b0b81c0c32b1381c0c52b1381c0c72b1b81c0c92b1b81c0cc2b2381c0ce2b2381c0d02b2381c0d22b1b81c0d52b1b81c0d72b1381c0d92b1381c0dc2b0b81c0de2b03846bce51aeba86b6ef1acbd06aef91aabfc6a5041a742c697111a2c6c6752b75b81c0d1378381c0cb279b81c0c727bb81c0c427d381c0c227eb81c0c0280381c0be281b81c0bd283381c0bc284b81c0bb285b81c0ba287381c0ba288b81c0b928a381c0b928bb81c0b828d381c0b828f381c0b7291381c0b7293381c0b6296b81c0b529a381c0b429e381c0b42a2381c0b32a5381c0b12a8381c0b02aab81c0af2acb81c0ae2ae381c0ae2b0381c0ad2b1b81c0ac2b3381c0ab2b4b81c0aa2b6381c0aa2b7b81c0aa2b8b81c0a92ba381c0aa2bb381c0aa2bc381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13295 :=
  Segment.checked (readColumns 128 0x8a381c045289b81c043288b81c042287381c040286381c08f478f8e12e0702391c3c383381c08e470ece04e0702351a3a37eb81c0b65b231183847c381c0cb65ad96c8c460dd5e4e0703599c36374b81c0de678d4daa351700d05cce0700d09d8e0700d09e0e0700cc9eae0700cc9f2e0700d09fae0700d0a02e0700d0a08e0700d4a0ee0700d4a16e0700d8a1ce0700dca22e0700e0a28e0700e4a2ee0700eca32e0700f0a38e0700f8a3ee0700fca42e070104a48e07010ca4ce070114a4ee070120a50e070128a52e070130a52e07013ca52e070148a50e070154a4ee070160a4ae07016ca44e07017ca3ee07018ca38e070198a32e0701a8a2ce0701b8a24e0701cca1ee0701dca18e0701eca12e070200a0ce070214a06e070228a00e07023c9fce0702509f6e0702689f2e0702809eee0702989e8e0702b09e4e0702cca6b2d77b81c0ba39dc89d8e07030ce7b1973b81c0ce39fc4067d0b19ec1c6790319dc00674fd19cbec66ef919b3dc668f6199bd4662f41983cc65cf31963cc654f21943cc64cf3191bcc642f418fbd4638f618cbdc62cf91893ec61cfe10000000000068b045b2bc16fae85c0b91702e85c4e0702e89c4e0702ec9c6e0702f49c6e0703009c6e0703089c6e0703189c6e0703249c4e0703389c0d4100007739c5e8e017bb81c0dd27cb81c0da27db81c0d627eb81c0d327f381c0d027fb81c0cd280b81c0ca281381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨120,128,256,276,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13979 :=
  Segment.checked (readColumns 128 0x1fce07031c9fce0703109fee0703049fee0702fc9fee0702f09fee0702e8a00e0702dca00e0702d4a00e0702c8a00e0702c09fee0702b89fee0702ac9fee0702a49fce07029c9fae0702949f8e0702909f6e0702889f4e0702809f2e07027c9f0e0702789eee0702709eae07026c9e8e0702689e4e0702649e0e0702609dce07025c9d8e0702589d4e0702589d0e0702549cae0702509c6e0702509c09316ea4c5b29316a24c59a9316325057e941733816c9627bb81c0da55a68e02e070358a14e07034ca22e070340a2ee070334a3ae070328a46e070320a50e070314a5ae07030ca62e070304a6ce0702fca74e0702f8a7ce0702f0a82e0702eca8ae0702e8a90e0702e8a96e0702e8a9ce0702e8aa2e0702e8aa8e0702e8aace0702ecab0e0702f0ab6e0702f0abae0702f8abee0702fcac0e070304ac2e070308ac4e070310ac6e070318ac8e070320acae070328acae070334acae07033cacce070344acae07034cacae070354acae070360ac8e070368ac8e070374ac6e01b138c6c0e71afbac6baf01adbd46b2fb1ab4006a9061a8430699131a3c746772d75b81c0d1378381c0cb27a381c0c627c381c0c327db81c0c127f381c0bf280b81c0bd282381c0bc283b81c0bb285381c0ba286b81c0b9288381c0b8289381c0b728ab81c0b728c381c0b628e381c0b628fb81c0b5291b81c0b5294381c0b4297381c0b429b381c0b329f381c0b22a3381c0b12a6381c0b02a9381c0af2abb81c0af2adb81c0ae2af381c0ad2b1381c0ac2b2b81c0ac2b4381c0ab2b5b81c0ab2b7381c0aa2b8b81c0aa2b9b81c0aa2bb381c0aa2bc381c0aa2bdb81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13079 :=
  Segment.checked (readColumns 128 0x8a381c043289381c041288381c03f287381c03d286381c08e470f0e12e0702351a3a383381c08d468e4e04e0702d96c8c460dd1fae0702d96c8b458d91f0e07032d96b65b22d1635579381c0d7668d0dd2e0703799c3336a8c85c032173381c031275b81c031278381c03127a381c03127c381c03127e381c031280381c032281b81c032283b81c033285381c034286b81c035288381c036289b81c03728b381c03828c381c03a28db81c03b28eb81c03d290381c03f291381c041292381c043292b81c045293381c048293381c04a293b81c04d293381c050292b81c053291b81c056290b81c05a28fb81c05d28e381c06128cb81c06528b381c069289b81c06d288381c071287381c075285b81c07a284381c07f283381c083281b81c088280b81c08e27f381c09327e381c09927d381c09e27bb81c0a527ab81c0ab279b81c0b2278381c0b929a4a9dae070308e751e74381c0ce39e4546790f19dc2c6750819cc146710219b3fc66afe19a3f0664fa198be465ef91973e0658f71953dc650f71933dc648f71913e063ef818ebe4634fa18bbec628fd187c004000000000001a2bf16caec5bcb91702e05c0b9171381c0b9271381c0bb271b81c0bc271b81c0bf271b81c0c2271b81c0c5271b81c0c9271381c0ce271381c0d4200000763985e4e017ab81c0dd27bb81c0d927c381c0d627d381c0d327db81c0d027e381c0cc27eb81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨120,128,276,296,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13061 :=
  Segment.checked (readColumns 128 0x1dce0703489e0e07033c9e2e07032c9e4e0703209e6e0703149e8e0703089eae0703009ece0702f49ece0702e89eee0702e09eee0702d49eee0702cc9f0e0702c09eee0702b89eee0702b09ece0702a89ece0702a49eae07029c9e8e0702949e6e07028c9e4e0702889e2e0702849e0e07027c9dee0702789dae0702749d6e0702709d4e07026c9d0e07026c9cce0702689c8e0702649c4e0702649be9816e2605b0981692605949816125c57697172b81629a27b381c0da280381c0d7284381c0d4287b81c0d028b381c0cd28e381c0ca291381c0c8293b81c0c5296381c0c2298381c0c029ab81c0bd29cb81c0bb29eb81c0ba2a0b81c0b82a2381c0b72a3b81c0b62a5b81c0b62a7381c0b52a8b81c0b52a9b81c0b62ab381c0b62acb81c0b72adb81c0b82aeb81c0b92afb81c0ba2b0b81c0bc2b1381c0bd2b1b81c0bf2b2381c0c12b2b81c0c42b3381c0c62b3b81c0c82b3b81c0ca2b3b81c0cc2b3b81c0cf2b3b81c0d12b3b81c0d32b3b81c0d62b3381c0d82b2b81c0db2b2381c0de2b1b806c4e51b0ba86beef1aebd46b6fb1ac4086ab091a944069b191a3495d0e070348ddae0703309e0e0703209e6e0703109eae0703089f0e0703009f4e0702f89f8e0702f09fee0702eca02e0702e8a06e0702e4a0ce0702e0a10e0702e0a14e0702e0a1ae0702dca1ee0702dca22e0702dca26e0702dca2ae0702e0a2ee0702e0a32e0702e0a38e0702e0a42e0702e0a4ee0702dca6ae0702dca871188b81c0b73a5c562ae0702d8ea3188c381c0b63aac6a34e0702d8eb4e0702d4abce0702d4ac52190b81c0b43b2c8a44e0702d0ed12492381c0b33b5c964ae0702ccedd2793b81c0b23b8ca250e0702c8ee92a95381c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13113 :=
  Segment.checked (readColumns 128 0x21ae0702552a4a386381c0944a120e16e07024d2646384b81c09249110e0ee0702452242382b81c09048100e04e0702e1708f478f91fee0702e1708f478f51f6e0702dd6e8e470f11eee07033198b75ba351a3a578b81c0d8658e4dd2e0703799c3836a0dc5c037172b81c036275381c036277381c035279381c03527b381c03527d381c03527eb81c036280b81c036282381c037283b81c038285381c038286381c039287b81c03a288b81c03c28a381c03d28b381c03f28c381c04028d381c04228e381c04428f381c046290381c048290b81c04a291b81c04d292381c04f292b81c052292381c055291381c058290381c05c28f381c05f28e381c06328cb81c06728b381c06a289b81c06f288381c073286b81c077285381c07c284381c081282b81c085281381c08b27fb81c09027eb81c09527d381c09b27c381c0a127ab81c0a7279b81c0ad278381c0b4277381c0bc275b81c0c429e485cce07033ce7f161a044067f0b19f41867b0119ebf4678f919dbd8674f419cbc4670f019bbb866cec19a3ac666ea1993a4660e8197ba065ae7195b9c654e719439c64ce719239c644e719039c63ae818dba0630e918aba8624eb187bb0618ed1843bc608f01803cc400001a2c916e30c5c0c317030c5c0c517031c5c0c91703345c4e0703449c0d6100000000000074381c0dc276381c0d62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨112,120,296,316,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 12756 :=
  Segment.checked (readColumns 128 0x1c6e0703509cce07033c9d2e0703289d6e0703189d8e07030c9dce0703009dee0702f09e0e0702e49e0e0702dc9e0e0702d09e0e0702c89e0e0702c09e0e0702b89e0e0702b09dee0702a89dee0702a09dce07029c9dae0702949d8e0702909d6e0702889d2e0702849d0e0702809cee07027c9cae0702789c6e0702749c09c16fa705b89b16c26c5a69a165a685869a15e2685669b179b81c0db27f381c0d7283b81c0d4287381c0d128ab81c0cd28db81c0ca290b81c0c7293381c0c4295b81c0c1298381c0be29a381c0bb29c381c0b829e381c0b62a0381c0b42a2381c0b32a3b81c0b22a5b81c0b12a7381c0b12a8b81c0b12aa381c0b12ab381c0b22acb81c0b22adb81c0b32aeb81c0b42afb81c0b52b0b81c0b72b1b81c0b92b2381c0bb2b2b81c0bd2b3381c0c02b3b81c0c22b4381c0c42b4381c0c62b4b81c0c92b4b81c0cb2b4b81c0ce2b4b81c0d02b4b81c0d32b4381c0d52b4381c0d82b3b81c0db2b3381c0de2b2b846c8e51b1ba86c2f01afbd86bafc1adc0c6b10a1aac486a11c73b81c0d33a4ca1d6e070330ddce07031c9e2e07030c9e8e0703009ece0702f49f0e0702ec9f4e0702e49f8e0702e09fce0702dca00e0702d8a04e0702d4a08e0702d0a0ee0702d0a12e0702cca16e0702cca1ae0702cca1ce0702d0a20e0702d0a24e0702d4a26e0702d8a2ae0702d8a2ee0702dca34e0702e0a3ce0702e0a4ae0702e0a7d0f87b81c0b93a4c5228e0702e4e9f178bb81c0b93aac6a34e0702e4eb31c8e381c0b93aec7a3ce0702e4ec32090381c0b93b2c8a44e0702e0ed12492381c0b83b5c964ae0702e0edd2793b81c0b83b84a250e0702dcee72994b81c0b73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13686 :=
  Segment.checked (readColumns 128 0x84381c0964b12ce0ee0702512848383381c09349918e08e0702492444381b81c0924910ce00e0702e57291489051fce0702e17090480fd1f4e0702e1708f478f91ece07033198b75ba391c3c578b81c0d7658ecdd4e0703759a3a3698e45be38172381c038274b81c037276b81c037278b81c03727ab81c03727c381c03727e381c03727fb81c037281381c038282b81c038283b81c039285381c03a286b81c03b287b81c03c289381c03e28a381c03f28b381c04128c381c04228d381c04428e381c04628f381c04828fb81c04a290b81c04d291381c04f291b81c052291b81c055291b81c058291b81c05b291381c05e290381c06228eb81c06528d381c06928bb81c06d28a381c071288b81c076287381c07a285b81c07f284381c084282b81c089281381c08e27fb81c09327e381c09927cb81c09f27bb81c0a527a381c0ab278b81c0b229dcc5dce0702e8e832675b81c0c23a2c75cee070334e8d141a3c3068f071a340868afc1a2be0688f41a1bc0686ed1a13ac682e91a039c67ee519f38c678e219db84674e019c38066ee070378a6ae070378a68e070374a64e070374a60e070374a5ee070374a5ae070374a56e070374a52e070374a4ce070374a48e070374a42e070378a3ee070378a38e070378a32e018bb80628e0188b8061ce1185b88610e3182b90602e617dbb44001a8ce170359accc2703345c0cf1703485c4e0703589c0dd100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨112,120,316,336,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12252 :=
  Segment.checked (readColumns 128 0x1bacd17031c5c6e07030c9c8e0702fc9cae0702f09cce0702e49cee0702d89cee0702d09cee0702c49cee0702bc9cce0702b49cce0702ac9cae0702a89cae0702a09c8e07029c9c6e0702949c0a417028c5bca216da845b0a016aa8059e9f16427c5809e15ca7855ea0179b81c0db27f381c0d8283381c0d4287381c0d128ab81c0ce28db81c0ca290b81c0c7293381c0c3296381c0be298381c0bb29ab81c0b829cb81c0b529eb81c0b22a0b81c0b02a2b81c0ae2a4381c0ad2a6381c0ac2a7b81c0ac2a9381c0ac2aab81c0ac2abb81c0ad2ad381c0ad2aeb81c0ae2afb81c0af2b0b81c0b02b1b81c0b22b2b81c0b42b3381c0b72b3b81c0b92b4b81c0bb2b5381c0bd2b5381c0c02b5b81c0c22b6381c0c52b6381c0c72b6381c0ca2b6381c0cc2b6381c0cf2b6381c0d22b6381c0d52b5b81c0d72b5b81c0da2b5381c0dd2b4b806d0e51b3ba86caf01b1bd86c2fd1afc106bb0c1acc59cce07034ceab1f75381c0cb3a84a1dae070314e913378381c0c1379381c0bd27ab81c0ba27bb81c0b827cb81c0b527db81c0b427e381c0b227f381c0b1280381c0b0280b81c0af281b81c0ae282b81c0ae283381c0ae284381c0ae284b81c0ae285b81c0af286381c0af286b81c0b0287b81c0b1288381c0b2288b81c0b4289b81c0b528a381c0b628ab81c0b828b381c0b928c381c0ba2a4ca23ae0702ecea3188c381c0bb3ab46e36e0702f0eb71d8eb81c0bc3afc7e3ee0702f4ec52190b81c0bd3b2c8a44e0702f4ed32492381c0bd3b649a4ce0702f4edd2793b81c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14159 :=
  Segment.checked (readColumns 128 0x206e070261304f381381c0974b934e02e0702592c4b380381c0bb5da552a4947fb81c0ba5d251284747eb81c0ba5d24d264547db81c0b95ca49244347c381c0cd66ae57291489055e8e0703499240378381c0d9650fcdd2e070379983d3690f05ba3b171b81c03b273b81c03a275b81c03a277b81c039279381c03927b381c03927cb81c03927e381c03a27fb81c03a280b81c03a282381c03b283b81c03c284b81c03d285b81c03e287381c03f288381c040289381c04228a381c04428b381c04528c381c04728cb81c04928db81c04b28e381c04e28f381c05028fb81c05328fb81c05528fb81c05828fb81c05b28f381c05f28eb81c06228e381c06528db81c06928cb81c06d28bb81c07128a381c075288381c079286b81c07e285381c083283b81c088281b81c08d280381c09227eb81c09827d381c09e27bb81c0a427ab81c0aa2a04c9e4e0702c4e8b2977b81c0b93a4485d6e070308e951973b81c0cc3a6440699091a640c696fd1a5bdc696f31a53b8692eb1a4ba0690e51a3b8c68ce11a2b80688e070378a86e070370a84e07036ca82e070368a80e070364a7ce070360a7ae07035ca76e07035ca74e070358a70e070358a6ce070354a6ae070354a66e070354a62e070354a5ce070354a58e070358a54e070358a4ee07035ca48e07035ca44e070360a3ee070364a38e070364a34e070368a2ee07036ca28e070370a22e070374a1ce070374a16e070378a10e0182380602e017e3805eee310713805c4e0703789c6e07036c9c6e0703689c0de100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨120,128,296,316,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12577 :=
  Segment.checked (readColumns 128 0x1c4e0703489cae0703309cee0703209d2e0703109d6e0703009d8e0702f49dae0702e89dae0702e09dce0702d49dce0702cc9dce0702c09dce0702b89dce0702b09dae0702a89dae0702a09d8e07029c9d6e0702949d4e0702909d2e07028c9d0e0702849cce0702809cae07027c9c6e0702789c4e0702749c09d16ea705b49b16aa6c5a09b1642685809a15ca685cae057a749eae070368a00e07035ca10e07034ca20e070340a2ce070334a3ae070324a44e070318a4ee07030ca58e070300a62e0702f4a6ce0702e8a74e0702e0a7ce0702d4a84e0702d0a8ae0702c8a92e0702c4a98e0702c0a9ee0702c0aa4e0702c0aaae0702c0ab0e0702c4ab4e0702c4abae0702c8abee0702ccac2e0702d0ac6e0702d8ac8e0702e0acce0702e8acee0702f0ad0e0702fcad2e070304ad2e07030cad4e070318ad6e070320ad6e070328ad6e070334ad6e07033cad6e070348ad4e070354ad4e07035cad2e070368ad0e070374acee01b33906cae91b1bb86c4f41b03ec6bb021adc206b1111aa46dd0e070344e9d2576381c0cb3a2cc5dee070318de2e0703089e6e0702fc9ece0702f09f0e0702e89f4e0702e49f8e0702dc9fce0702d8a00e0702d4a04e0702d0a08e0702cca0ce0702cca10e0702c8a14e0702c8a18e0702c8a1ae0702cca1ee0702cca20e0702d0a24e0702d0a26e0702d4a2ae0702d8a2ee0702dca34e0702dca3ae0702e0a44e0702e0a871188b81c0b93a645a2ce0702e4ea5198cb81c0b93abc6e36e0702e4eb71d8eb81c0b93afc7e3ee0702e4ec72190b81c0b93b348e46e0702e0ed32492381c0b83b649a4ce0702e0edf2793b81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13791 :=
  Segment.checked (readColumns 128 0x84381c0974b938e0ee0702592c4c383381c0954a928e0ae0702512848382381c09349918e04e0702e57292491111fee0702e57291489091fae0702e17090481011f2e07033198b85c241203f57ab81c0d2650f4de0e070365943c374381c0de668ecda83a1700e45c8e0700e49d2e0700e09dae0700e09e2e0700e09e8e0700e09f0e0700e09f6e0700e09fce0700e0a02e0700e4a08e0700e4a0ee0700e8a12e0700eca18e0700f0a1ce0700f4a22e0700f8a26e070100a2ae070104a2ee07010ca32e070114a36e07011ca38e070124a3ce07012ca3ee070134a42e070140a44e07014ca44e070154a42e070160a42e070170a40e07017ca3ee070188a3ae070198a34e0701a8a2ee0701b8a28e0701c8a20e0701d8a1ae0701eca14e0701fca0ee070210a08e070224a02e07023c9fce0702509f8e0702689f2e0702809ece0702989e6e0702b09e2e0702cca7b2e77381c0bb3a1491d6e070310e8b1b73381c0cf3a344868f0b1a341868d001a2bec688f61a23c8686ef1a13b0682ea1a039c67ee519f39067ae219e384676e019d380670e070378a6ee070374a6ae070374a68e070370a64e070370a60e070370a5ce070370a5ae07036ca56e07036ca52e070370a4ce070370a48e070370a42e070374a3ee070374a38e070374a32e070378a2ee070378a28e0188b8061ce0185b80610e1182b88604e317f3945eeed10000703445c0d11703505c0d8100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨120,128,316,336,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 12030 :=
  Segment.checked (readColumns 128 0x1b4cc16f3185c0c2171381c0be271b81c0bb272381c0b8272381c0b5272b81c0b2272381c0b0272381c0ae272381c0ac271b81c0aa271b81c0a9271381c0a72702985bea516f2905b8a316ca885aca1169280598a016227c5789f15b27c5cae017ab81c0da27fb81c0d7284381c0d4287b81c0d128b381c0cd28e381c0ca291381c0c6294381c0c3296b81c0bf299381c0ba29b381c0b729d381c0b429f381c0b12a1381c0af2a3381c0ae2a5381c0ac2a6b81c0ac2a8381c0ab2a9b81c0ab2ab381c0ab2acb81c0ac2ae381c0ac2af381c0ad2b0381c0ae2b1b81c0af2b2381c0b12b3381c0b42b3b81c0b62b4b81c0b82b5381c0ba2b5b81c0bd2b6381c0bf2b6b81c0c12b6b81c0c42b7381c0c62b7381c0c92b7381c0cc2b7381c0ce2b7381c0d12b7381c0d42b6b81c0d72b6b81c0da2b6381c0dd2b5b806d4e41b4ba46ceef1b33d86c8fd1b14106bf0c1ae455cee070344eb11e75b81c0ca3aa499dce070310e9d2f78381c0c0379b81c0bc27ab81c0b927bb81c0b727cb81c0b427db81c0b327e381c0b127f381c0b0280381c0af280b81c0ae281b81c0ad282381c0ad283381c0ad283b81c0ad284b81c0ad285381c0ae285b81c0ae286b81c0af287381c0b0287b81c0b1288381c0b2288b81c0b3289381c0b5289381c0b6289b81c0b828a381c0b92a04ea2ae0702e8e9b2a8c381c0bb3a9cda6d198cb81c0bc4ac47238e0702f0ebb1e8f381c0bc3b048240e0702f4ec92291381c0bd3b3c8e46e0702f4ed52592b81c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14255 :=
  Segment.checked (readColumns 128 0x81b81c09a4d14ce04e0702f57a994c945202e0702f178974b939200e0702ed76964b1311fee0702ed76954a9291fce0702e974944a1211f8e0702e97493499191f4e0703359ab95ca49244457bb81c0cf6310cde6e0703558e41377b81c0da64100dd0e070379983e3698f45be3c171b81c03c273b81c03b275b81c03b277b81c03a279381c03a27ab81c03a27c381c03a27db81c03a27f381c03b280b81c03b281b81c03c283381c03d284381c03e285381c03f286b81c040287b81c041288b81c043289b81c04428ab81c04628b381c04828c381c04a28d381c04c28db81c04e28e381c05128eb81c05328eb81c05628eb81c05928eb81c05c28e381c05f28e381c06328d381c06628cb81c06a28bb81c06e28ab81c071289b81c076288381c07a286b81c07f284b81c083283381c088281b81c08e280381c09327eb81c09927d381c09f27bb81c0a527a381c0ab2a04c1e2e0702c8e8b2777381c0ba3a4481d6e07030ce951873381c0cf3a5c3c697081a5c08696fc1a53d8694f11a4bb4692ea1a439c68ee41a3b8868ce01a2b81c0de2a2381c0dd2a1b81c0db2a1381c0da2a0381c0d929fb81c0d829f381c0d729e381c0d629db81c0d629cb81c0d529c381c0d529b381c0d429a381c0d4299381c0d4298381c0d4297381c0d4296381c0d4294b81c0d5293b81c0d5292381c0d6290b81c0d728fb81c0d728e381c0d828cb81c0d928b381c0da28a381c0db288b81c0dc287381c0dd285381c0dd283b81c0de282380602e017eb805f0e0179ba5d2e02713805c6e0171b81c0dd271b81c0dc200000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨112,128,256,336,81920,90112⟩ := (cutB 296 (cutA 120 (cutB 276 (cutF 86016 b0_ok b1_ok) b2_ok) (cutB 276 (cutF 86016 b3_ok b4_ok) b5_ok)) (cutA 120 (cutB 316 b6_ok b7_ok) (cutB 316 b8_ok b9_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
