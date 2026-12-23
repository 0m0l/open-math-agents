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
def b0 : Box := ⟨112,120,256,272,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14039 :=
  Segment.checked (readColumns 128 0x1fce0703189fee07030c9fee0703009fee0702f89fee0702f09fee0702e49fee0702dc9fee0702d09fee0702c89fee0702c09fce0702b89fce0702b09fae0702a89f8e0702a09f6e0702989f4e0702949f2e07028c9f0e0702889eee0702809eae07027c9e8e0702789e4e0702749e0e0702709dce07026c9d8e0702689d4e0702689d0e0702649cce0702649c8e0702609c09816fa605b69716ba605a498165a645889915e2685689c17ab81c0da280381c0d6284b81c0d3288381c0d128bb81c0ce28eb81c0cb291381c0c9294381c0c7296b81c0c5298b81c0c329ab81c0c129d381c0c029f381c0be2a0b81c0bd2a2b81c0bc2a4381c0bc2a5b81c0bc2a7381c0bb2a8b81c0bc2aa381c0bc2ab381c0bc2ac381c0bd2adb81c0be2aeb81c0bf2afb81c0c02b0381c0c22b0b81c0c42b1381c0c62b1b81c0c82b2381c0ca2b2b81c0cc2b2b81c0ce2b2b81c0d02b2b81c0d22b2b81c0d52b2b81c0d72b2b81c0d92b2381c0dc2b1b81c0de2b13886c2e61b03a86bcef1ae3d06b4f91ac3f86ab041a942869d111a4c6068522175b81c0d2279381c0cb27b381c0c627d381c0c327f381c0c0280b81c0be282b81c0bc284381c0bb285b81c0b9287381c0b8288b81c0b728a381c0b728bb81c0b628db81c0b528f381c0b4291381c0b4293381c0b3295b81c0b2298b81c0b229bb81c0b129fb81c0b02a2b81c0b02a6381c0af2a8b81c0ae2abb81c0ad2adb81c0ac2afb81c0ab2b1381c0ab2b3381c0aa2b4b81c0a92b6381c0a92b7b81c0a92b9381c0a82bab81c0a82bbb81c0a82bd381c0a82be381c0a92bf381c0a92c0b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12954 :=
  Segment.checked (readColumns 128 0x8a381c03d289381c03b288381c03a286b81c08c460e0e14e07022d1636383b81c08b458d4e06e070229143437fb81c0b55aa25123247d381c0cb65ad56a89448c55e8e070355aad06832994b45a2211030776381c0dd670c0da82f1700b85cce0700b89d6e0700b89e0e0700b89e8e0700b89f0e0700b89f8e0700b8a00e0700bca08e0700bca0ee0700c0a14e0700c4a1ae0700c8a20e0700cca26e0700d0a2ce0700d4a32e0700dca36e0700e4a3ae0700e8a40e0700f0a42e0700f8a44e070100a46e07010ca48e070114a48e070120a48e07012ca48e070134a44e070144a42e070150a3ee07015ca38e07016ca34e070178a2ee070188a2ae070198a24e0701a8a20e0701bca1ae0701cca16e0701e0a10e0701f0a0ce070204a08e070218a04e07022c9fee0702449fae0702589f6e0702709f2e0702889eee0702a49e8e0702c09e4e0702dc9dee070300a672875381c0ca39c4706731519c44866f0f19b43066b0919a41c66505198c0c6610219740065b00195bfc652ff193bf864afe191bf8642ff18fbfc6390018cc0462d03189414400000000000196bb16aad85b6b31702c85c0b2171381c0b2271b81c0b3271b81c0b4272381c0b6272381c0b8272b81c0bb272b81c0be272381c0c2272381c0c6271b81c0cb271381c0d2270370400001e4e117ab81c0de27bb81c0db27cb81c0d727d381c0d427db81c0d127e381c0ce27eb81c0cb27f381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨112,120,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13828 :=
  Segment.checked (readColumns 128 0x7cb81c0c927d381c0c627d381c0c427d381c0c127d381c0bf27d381c0bd27d381c0ba27d381c0b827d381c0b627d381c0b327d381c0b127d381c0af27cb81c0ad27c381c0ac27bb81c0aa27b381c0a827ab81c0a727a381c0a5279b81c0a4278b81c0a3278381c0a2277381c0a1276381c0a0275b81c09f274b81c09e273b81c09e272b81c09d271b81c09c2702705bc9c16da705ae9c169a7059a9d16327857c9f15ba8041eae070368a00e070358a12e07034ca22e070344a30e070338a3ce070330a46e070328a52e07031ca5ce070318a64e070310a6ee070308a76e070304a7ee070300a86e0702fca8ce0702f8a92e0702f8a9ae0702f4aa0e0702f4aa6e0702f4aaae0702f4ab0e0702f8ab4e0702fcab8e0702fcabce070300ac0e070304ac4e07030cac6e070314ac8e07031cacae070324acce07032cacce070334acee07033cacee070344acee07034cacee070354acee070360acce070368acce070374acae01b238c6c6e71b0bb06c0f01af3d46b8fa1acc006af061a9c306a1121a5c6868924176381c0d2279381c0ca27bb81c0c527db81c0c227fb81c0bf281381c0bd283381c0bb284b81c0b9286381c0b8287b81c0b7289381c0b628b381c0b528cb81c0b428e381c0b3290381c0b2292381c0b2294381c0b1296b81c0b1299381c0b029cb81c0af2a0381c0af2a3b81c0ae2a6b81c0ad2a9b81c0ad2ac381c0ac2aeb81c0ab2b0b81c0ab2b2381c0aa2b4381c0aa2b5b81c0a92b7381c0a92b8b81c0a92ba381c0a92bbb81c0a82bcb81c0a92be381c0a92bf381c0a92c0b81c0aa2c1b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12703 :=
  Segment.checked (readColumns 128 0x8a381c03b289381c039288381c037286b81c08b458d8e14e0702291434383b81c08a450cce06e070225123137fb81c0b45a221103047d381c0ca652d16888440bd5e8e07034d9e2e376381c0dd670b4da62c16f8b05cae0700b09d6e0700ac9dee0700ac9e8e0700ac9f0e0700b09f8e0700b0a00e0700b0a06e0700b4a0ce0700b8a14e0700b8a1ae0700bca20e0700c4a24e0700c8a2ae0700cca2ee0700d4a34e0700d8a38e0700e0a3ce0700e8a40e0700f0a42e0700f8a42e070104a44e07010ca44e070118a44e070124a42e070130a40e07013ca3ce070148a38e070154a34e070164a30e070174a2ce070180a26e070190a22e0701a4a1ee0701b4a1ae0701c4a14e0701d8a10e0701eca0ce070200a08e070214a04e070228a00e0702409fce0702549f8e07026c9f4e0702849f0e0702a09eae0702bc9e6e0702d89e0e0702fc9d6e070328a652319a47066918199c5466512198c3c6610d197c2c65d0919641c65706194c1465105193410649041914106410418f4106370518c41862b0810000000000000065ae85aab416dac85beb11702c45c4e0702c49c6e0702c89c6e0702cc9c8e0702d49c8e0702dc9c8e0702e89c8e0702f49c8e0703049c8e0703149c6e07032c9c4e0703449c0dc100000076b8c5e2e0179b81c0db27ab81c0d827b381c0d527bb81c0d227c381c0cf27cb81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨112,120,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13997 :=
  Segment.checked (readColumns 128 0x7a381c0cd27ab81c0ca27ab81c0c827b381c0c527bb81c0c227bb81c0bf27c381c0bd27c381c0ba27c381c0b827c381c0b527cb81c0b327c381c0b027c381c0ae27bb81c0ac27bb81c0ab27b381c0a927ab81c0a727a381c0a5279b81c0a4279381c0a2278b81c0a1277b81c0a0277381c09f276381c09e275b81c09d274b81c09c273b81c09b272b81c09a271b81c09a2702645bc9916da605ae981692605989816226057a9815b2685eae07036950a0380381c0d6284b81c0d3288381c0d028bb81c0cd28eb81c0ca291b81c0c8294381c0c5296b81c0c3299381c0c029b381c0be29db81c0bc29f381c0bb2a1381c0b92a3381c0b82a4b81c0b82a6381c0b72a7b81c0b72a9381c0b72aab81c0b72ac381c0b82ad381c0b82ae381c0b92af381c0ba2b0381c0bb2b1381c0bd2b1b81c0bf2b2b81c0c12b3381c0c32b3b81c0c52b3b81c0c72b4381c0ca2b4381c0cc2b4381c0ce2b4b81c0d12b4381c0d32b4381c0d62b4381c0d82b3b81c0db2b3381c0de2b33806c8e51b1ba46c4ee1b03cc6bcf81ae3f46b3031ab4246a70f1a7c5c6932275381c0d239ecc9e0e070328de8e0703149f0e0703049f6e0702f89fce0702eca02e0702e4a08e0702dca0ee0702d8a14e0702d4a1ae0702d0a20e0702cca26e0702c8a2ce0702c8a32e0702c4a38e0702c4a3ee0702c4a46e0702c4a4ee0702c4a58e0702c4a66e0702c4a78e0702c4a8ae0702c0a98e0702c0aa4e0702bcaaee0702bcab6e0702bcabee0702bcac4e0702b8acce0702b8ad2e0702b8ad8e0702b4adee0702b4ae4e0702b4ae8e0702b4aeee0702b4af52d96b81c0ad3be4ba5ce0702b4efd2f97b81c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13532 :=
  Segment.checked (readColumns 128 0x88b81c09048100e1ee07023d1e3e386b81c03c285b81c08d468e8e10e0702351a39382b81c08c460dce04e0702d96c8b458d91fce0702d56a8a450d11f2e07032d96b55aa291433579b81c0d4670c8dd6e0703759c313698c05be30172b81c02f275381c02f277b81c02f279b81c02f27bb81c02f27db81c02f27fb81c030281381c030283381c031284b81c032286381c032287b81c034288b81c03528a381c03628bb81c03728cb81c03928db81c03b28f381c03d290381c03e291381c041292381c043293381c045293b81c048293b81c04a293b81c04d293381c050292381c053291381c057290381c05a28f381c05e28db81c06128c381c06528b381c069289b81c06e288381c072286b81c077285b81c07b284381c080283381c085281b81c08a280b81c09027f381c09527e381c09b27cb81c0a127bb81c0a827a381c0af279381c0b629e49ddce0702fce7f1e75381c0ca3a0c546830f1a0c2c6810719fc1067d0019ebf8678fb19dbe4674f719cbd8670f419b3cc66af219a3c4664f0198bc065eef196bbc656ef1953b8650ee1933b8648ee1913bc640ef18ebc0634f018c3c462af2188bcc61cf4185bd860cf810000682f85b2ba16f2e05c0b81702e05c0ba171381c0bb271381c0be271381c0c0271b81c0c4271b81c0c8271381c0cc271381c0d22703744000000001cce4176381c0dc277b81c0d8278b81c0d4279b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨112,120,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13762 :=
  Segment.checked (readColumns 128 0x76381c0d3277381c0d0277b81c0cd278381c0ca278b81c0c7279381c0c4279381c0c1279b81c0be279b81c0bc279b81c0b9279b81c0b727a381c0b4279b81c0b2279b81c0b0279381c0af278b81c0ad278b81c0ab278381c0a9277b81c0a8277381c0a6276b81c0a5275b81c0a4275381c0a3274381c0a2273b81c0a1272b81c0a0271b81c09f2702785be9e16ea745b49d16b2745a49d166a7058e9d1602745709e157a845eae070368a02e070358a14e07034ca22e070340a30e070334a3ce07032ca48e070320a52e070318a5ce070310a66e070308a70e070300a78e0702f8a80e0702f4a88e0702eca8ee0702e8a96e0702e8a9ce0702e4aa2e0702e4aa8e0702e4aaee0702e4ab2e0702e4ab8e0702e8abce0702ecac0e0702f0ac4e0702f4ac8e0702f8acae070300acce070308acee070310ad0e070318ad2e070320ad4e07032cad4e070334ad4e07033cad4e070348ad4e070350ad4e07035cad4e070364ad2e070370ad0e070378acee21b33986caeb1b1bbc6c4f41b03e46baff1adc146b10b1aac446a3191a5491d4e070344e7d3478b81c0c937ab81c0c427cb81c0c027e381c0bd280381c0ba281b81c0b8283381c0b6284b81c0b5286381c0b3287b81c0b2289381c0b128ab81c0b128c381c0b028db81c0af28f381c0af290b81c0af292381c0af294381c0af297381c0af29ab81c0af29f381c0af2a3381c0af2a7381c0ae2aa381c0ae2acb81c0ae2aeb81c0ae2b0b81c0ae2b2381c0ae2b4381c0ad2b5b81c0ad2b7381c0ad2b8b81c0ad2ba4aa54e0702b4eef2b95b81c0ad3bccb258e0702b4ef92e97381c0ad3bf4be5ee0702b8f033098381c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13355 :=
  Segment.checked (readColumns 128 0x88b81c08f478f4e1ee0702391c3b386b81c08d468e8e16e0702311838384381c08b458d8e0ae07022d1635381381c0b55aa29143347f381c0b55aa25123247cb81c0cb65ad56a89448c55e6e0703559a30375b81c0dd668bcda62e16f8b45cae0700b49d4e0700b49dce0700b49e6e0700b49eee0700b49f6e0700b49fce0700b4a04e0700b8a0ae0700b8a10e0700bca16e0700c0a1ce0700c4a20e0700c8a26e0700d0a2ae0700d4a30e0700dca34e0700e4a38e0700e8a3ce0700f0a40e0700f8a44e070104a46e07010ca48e070118a4ae070120a48e07012ca46e070138a42e070144a3ee070154a3ae070160a36e070170a32e070180a2ce070190a28e0701a0a24e0701b0a1ee0701c0a1ae0701d4a14e0701e8a10e0701fca0ce070210a06e070224a02e07023c9fee0702509f8e0702689f4e0702809f0e07029c9eae0702b89e6e0702d89dee0702fca772375381c0ca39f46867f1319f44067b0c19ec206790519dc086750019cbf4670fc19bbe866cf819abdc668f61993d4662f4197bcc65cf31963c8656f2194bc864ef1192bc4646f1190bc463ef218ebc8634f218c3cc62af41893d461ef6185bdc610f8180bf44001a0bc16cae05bcb71702dc5c0b71702e45c4e0702ec9c4e0702f49c4e0703009c6e07030c9c6e07031c9c6e0703309c4e0703489c0dd100000000000073b81c0dd275381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨120,128,256,272,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14010 :=
  Segment.checked (readColumns 128 0x1f8e0703209f8e0703149f8e07030c9fae0703009fae0702f89fae0702ec9fae0702e49fae0702d89fae0702d09fae0702c89fae0702bc9fae0702b49f8e0702ac9f6e0702a49f6e0702a09f4e0702989f2e0702909f0e07028c9ece0702849eae0702809e8e07027c9e4e0702749e2e0702709dee07026c9dae07026c9d6e0702689d2e0702649cee0702649cae0702609c6e0702609c09716ea5c5b49716aa5c5a097164a605849815da645cce058a6c9eee070364a04e070358a14e07034ca24e070340a30e070334a3ce07032ca48e070320a52e070318a5ce070310a66e070308a6ee070300a76e0702fca7ee0702f4a86e0702f0a8ce0702eca94e0702eca9ae0702e8aa0e0702e8aa6e0702e8aaae0702ecab0e0702ecab4e0702f0ab8e0702f4abce0702f8ac0e0702fcac4e070304ac6e07030cac8e070310acae070318acce070320acce07032cacee070334acee07033cacee070344acee07034cacee070358acee070360acce07036cacce070374acae01b23906c4e81b0bb46bef21aebdc6b6fc1ac4086ab081a943869d141a4c7867f2c76381c0d0379381c0ca27b381c0c527d381c0c227eb81c0bf280b81c0bd282381c0bb283b81c0ba285381c0b9286b81c0b8288381c0b7289b81c0b628b381c0b528cb81c0b428e381c0b4290381c0b3292381c0b2294381c0b2296b81c0b129a381c0b129db81c0b02a1b81c0af2a5381c0ae2a8381c0ad2aab81c0ac2ad381c0ac2af381c0ab2b0b81c0ab2b2b81c0aa2b4381c0aa2b5b81c0a92b7381c0a92b8b81c0a82ba381c0a82bb381c0a82bcb81c0a92bdb81c0a92bf381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13037 :=
  Segment.checked (readColumns 128 0x8ab81c040289b81c03e288b81c03c287b81c08d468e8e1ae0702351a39385381c08c460dce0ce07022d1636381381c0b55aa29143447f381c0b55aa29143347cb81c0cb65ad56a89448c95e4e07035d9a31374b81c0de670c0daa301700bc5cce0700bc9d6e0700b89e0e0700b89e8e0700b89f0e0700bc9f8e0700bca00e0700bca06e0700c0a0ee0700c4a14e0700c4a1ae0700c8a20e0700cca26e0700d4a2ae0700d8a30e0700e0a34e0700e4a3ae0700eca3ee0700f4a42e0700fca46e070104a46e07010ca48e070118a48e070120a4ae07012ca48e070138a46e070144a42e070150a3ee070160a38e07016ca34e07017ca2ee07018ca2ae07019ca24e0701aca20e0701bca1ae0701cca16e0701e0a10e0701f4a0ce070208a08e07021ca02e0702309fee0702449fae07025c9f6e0702749f0e07028c9ece0702a89e8e0702c49e2e0702e09dce070304a6b2474b81c0cd39cc646731419c44066f0d19b42866b0719a41466702198c04660ff197bf865afd195bf4654fc1943f064cfc1923f0644fc1903f063afd18dbf4630fe18ac0062302100000000000066af85acb816e2d85c0b51702d45c4e0702d89c6e0702dc9c6e0702e09c8e0702e89c8e0702f49c8e0703009c8e07030c9c6e0703209c6e0703349c4e0703508000001e0e1179b81c0dd27ab81c0da27bb81c0d727c381c0d427cb81c0d127d381c0ce27db81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨120,128,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13802 :=
  Segment.checked (readColumns 128 0x7bb81c0cb27bb81c0c927c381c0c627c381c0c327c381c0c127c381c0bf27c381c0bc27cb81c0ba27cb81c0b727c381c0b527c381c0b327c381c0b127c381c0af27bb81c0ad27b381c0ab27ab81c0a927a381c0a8279b81c0a6279381c0a5278b81c0a4278381c0a2277381c0a1276b81c0a0275b81c09f274b81c09e273b81c09e273381c09d272381c09c2702705be9c16e26c5b29b16b26c5a29b165a705889d15ea7856a9f1733805f0e070364a06e070354a16e070348a26e070340a32e070334a3ee07032ca4ae070324a54e07031ca5ee070314a68e07030ca70e070304a78e070300a80e0702fca88e0702f8a90e0702f4a96e0702f0a9ce0702f0aa2e0702f0aa8e0702f0aaee0702f0ab2e0702f4ab8e0702f4abce0702f8ac0e0702fcac4e070300ac8e070308acae070310acce070318acee07031cad0e070324ad0e07032cad2e070338ad2e070340ad2e070348ad2e070350ad2e07035cad2e070364ad0e07036cacee070378acce11b2b946c8ea1b1bb86c2f31afbe06bafe1ad40c6af091aa43c6a1161a5c7c6812e76b81c0d0379b81c0c927bb81c0c527db81c0c127f381c0be281381c0bc282b81c0ba284381c0b8285b81c0b7287381c0b6288b81c0b528a381c0b428bb81c0b328db81c0b228f381c0b2291381c0b1293381c0b0295381c0b0297b81c0af29ab81c0af29eb81c0ae2a2b81c0ae2a6381c0ad2a9381c0ac2abb81c0ab2ae381c0ab2b0381c0ab2b1b81c0aa2b3b81c0aa2b5381c0a92b6b81c0a92b8381c0a92b9b81c0a92bb381c0a92bcb81c0a92bdb81c0a92bf4be5ee0702a4f013098381c0aa3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12798 :=
  Segment.checked (readColumns 128 0x22ae07023d1e3e389b81c08e470f0e22e0702351a3a387b81c08c460e0e1ae07022d1636385381c08b458d4e0ce0702291433381b81c0b55aa25123247f381c0b55aa25123147cb81c0ca652d16888440c15e4e07035d982f374b81c0de670b8da82d1700b45cce0700b09d6e0700b09dee0700b09e8e0700b09f0e0700b09f8e0700b09fee0700b4a06e0700b4a0ce0700b8a12e0700bca18e0700c0a1ee0700c4a24e0700c8a28e0700d0a2ee0700d4a32e0700dca36e0700e4a3ae0700eca3ee0700f4a42e0700fca42e070104a44e070110a44e070118a44e070124a42e070130a40e07013ca3ce070148a38e070158a34e070164a30e070174a2ce070184a26e070194a22e0701a4a1ee0701b4a18e0701c8a14e0701dca10e0701eca0ce070200a08e070214a04e07022ca00e0702409fce0702589f6e0702709f2e0702889eee0702a49eae0702c09e4e0702e09dee0703049d2e070334a692019ac6466916199c4c66510198c346610a197c2065d07196c146570419540c65102193c0864b01191c046430118fc0463b0118d40862f0318a414621071000000000000066af05acb716e2d45c0b41702d05c4e0702d49c6e0702d89c6e0702dc9c6e0702e89c8e0702f09c8e0702fc9c8e07030c9c6e07031c9c6e0703349c4e07034c80000001d6e3177b81c0de278b81c0db279b81c0d827a381c0d427ab81c0d127b381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨120,128,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13920 :=
  Segment.checked (readColumns 128 0x78381c0d1278b81c0ce279381c0cb279b81c0c827a381c0c527a381c0c227ab81c0bf27ab81c0bd27b381c0ba27b381c0b727b381c0b527bb81c0b327bb81c0b027b381c0ae27b381c0ac27ab81c0aa27a381c0a9279b81c0a7279b81c0a5279381c0a4278b81c0a2277b81c0a1277381c0a0276381c09e275b81c09d274b81c09c273b81c09b273381c09b272381c09a2702645be9916e2605b29816aa605a097164a5c5849715e25c5cce059a649f0e070364a04e070354a16e070348a24e07033ca32e070330a3ee070328a4ae07031ca54e070310a5ee070308a66e0702fca70e0702f4a78e0702eca80e0702e8a88e0702e0a8ee0702dca96e0702d8a9ce0702d8aa2e0702d8aa8e0702d8aaee0702d8ab2e0702d8ab8e0702dcabce0702e0ac0e0702e4ac4e0702e8ac8e0702f0acae0702f8acce070300acee070308ad0e070310ad2e070318ad4e070324ad4e07032cad4e070334ad4e070340ad4e070348ad4e070354ad4e07035cad2e070368ad2e070374ad0e01b3b8c6cce71b23b06c6f11b0bd86befb1ae4046b5071abc346a7151a747dd6e070340e8f2a78381c0c937a381c0c427c381c0c027db81c0bd27f381c0bb280b81c0b8282381c0b7283b81c0b5284b81c0b4286381c0b3287b81c0b2289381c0b128ab81c0b128bb81c0b028d381c0b028eb81c0b0290381c0b0292381c0b0294381c0b0297381c0b029bb81c0b02a0b81c0b02a5381c0af2a8381c0af2aab81c0af2ad381c0af2aeb81c0ae2b0b81c0ae2b2381c0ae2b4381c0ae2b5b81c0ad2b749e4ee0702b4ee32894381c0ad3b9ca652e0702b4eed2b95b81c0ad3bccb258e0702b4ef72d96b81c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13616 :=
  Segment.checked (readColumns 128 0x222e0702492443388381c09148904e1ce070241203f386b81c08f478f4e14e0702391c3b384381c08d468e4e0ae0702d96c8c460e1202e0702d96c8b458d91fae0702d96c8b458d51f0e07032d96b55aa291434579381c0d8660ccdd2e0703799c3236a0c45c031172b81c030275381c030277b81c030279b81c03027bb81c03027db81c03027f381c030281381c031282b81c031284381c032285b81c033287381c034288b81c035289b81c03728b381c03828c381c03a28db81c03b28eb81c03d28fb81c03f290b81c041291b81c043292b81c046293381c048293b81c04b293b81c04e293381c051292381c054291381c057290381c05b28f381c05e28db81c06228c381c06628ab81c06a289b81c06e288381c073286b81c077285381c07c284381c081282b81c086281b81c08b280381c09027f381c09627db81c09c27cb81c0a227b381c0a927a381c0b0278b81c0b829e495dae070304e7f1c74381c0cd3a0c4c6830e1a042867f0619fc0867cff19ebf0678fa19dbdc674f619cbd066ef319b3c466af0199bbc664ef1983b865eed196bb4656ed1953b0650ec1933b0648ec1913b0640ed18ebb4636ee18c3bc62aef1893c061ef11863c8610f41823d840001a2c116d2f45bebb1702ec5c0bc1702f85c0c0171381c0c2271381c0c6271381c0c9271381c0ce271381c0d420000000000074381c0de276381c0d9277381c0d42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨120,128,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13658 :=
  Segment.checked (readColumns 128 0x73381c0d9274b81c0d4275b81c0d0276381c0cd276b81c0ca277381c0c7277b81c0c4278381c0c1278381c0be278b81c0bc278b81c0b9278b81c0b7279381c0b4278b81c0b2278b81c0b0278381c0ae278381c0ad277b81c0ab277381c0a9276b81c0a8276381c0a6275b81c0a5275381c0a3274381c0a2273b81c0a1272b81c0a0272381c0a0271381c09f2702785bc9d16da745b09d16aa705a09c165a7058a9c15ea7056e9d17338156a227c381c0d9281b81c0d5285b81c0d2289b81c0cf28d381c0cd290381c0ca293381c0c8295b81c0c5298381c0c329ab81c0c129cb81c0bf29eb81c0bd2a0b81c0bc2a2b81c0ba2a4b81c0b92a6381c0b82a7b81c0b82a9381c0b82aab81c0b82ac381c0b82adb81c0b82aeb81c0b92b0381c0b92b1381c0ba2b2381c0bb2b2b81c0bd2b3b81c0bf2b4381c0c12b4b81c0c32b5381c0c52b5b81c0c72b5b81c0ca2b6381c0cc2b6381c0ce2b6381c0d12b6381c0d32b6381c0d62b6381c0d82b5b81c0db2b5381c0dd2b53806d2e51b3ba46ccee1b23c86c4f81b03f46bd031ae4246b30f1aac5c6a12176381c0cf3a44b1e2e070320deae07030c9f2e0702fc9f8e0702f09fee0702e8a04e0702dca0ae0702d4a10e0702d0a16e0702c8a1ce0702c4a22e0702c0a26e0702c0a2ce0702bca32e0702bca38e0702b8a3ee0702b8a44e0702b8a4ae0702b8a54e0702b8a60e0702b8a72e0702b8a86e0702b8a96e0702b8aa5198cb81c0ae3abc6e36e0702b8eb8e0702b8abee0702b8ac6e0702b4acee0702b4ad4e0702b4adb2693381c0ad3b84a250e0702b4ee72994b81c0ad3bb4ae56e0702b4ef12c96381c0ad3bdcb65ae0702b4efb2e97381c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13475 :=
  Segment.checked (readColumns 128 0x88b81c09048100e20e07023d1e3e387381c08e470f0e18e0702351a3a385381c08d468e4e10e0702311837382b81c0b65b22d1636480b81c0b55aa29143447eb81c0b55aa29143347c381c0cb65ad56a89448c95e4e0703619631374b81c0de668c0da82f1700b85cae0700b89d4e0700b89dce0700b49e6e0700b49eee0700b49f4e0700b89fce0700b8a02e0700b8a08e0700bca0ee0700c0a14e0700c4a1ae0700c8a20e0700cca24e0700d0a2ae0700d8a2ee0700dca32e0700e4a36e0700eca3ae0700f4a3ee0700fca42e070104a46e070110a48e070118a4ae070124a48e070130a46e07013ca42e070148a3ee070154a3ae070164a36e070170a32e070180a2ce070190a28e0701a0a22e0701b4a1ee0701c4a18e0701d8a14e0701e8a10e0701fca0ae070210a06e070228a02e07023c9fce0702549f8e07026c9f4e0702849eee0702a09eae0702bc9e4e0702dca6b2e77381c0c039e485d2e070330e7d1719f44867d0e19ec286790619e40c6770019d3f8672fc19c3e866ef819b3dc66af5199bd0664f3198bc865ef21973c4658f01953c0652f0193bbc64aef191bbc642ef18fbbc63af018d3c0630f118abc4624f2187bcc618f4184bd460af617f3ec4001a4bf16d2ec5beba1702e85c0bb1702f45c0bf171381c0c2271381c0c5271381c0c9271381c0ce271381c0d4200000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨112,120,288,304,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12615 :=
  Segment.checked (readColumns 128 0x1c0d4172381c0ce273381c0ca274381c0c6274b81c0c3275381c0c0275b81c0bd275b81c0bb276381c0b8275b81c0b6275b81c0b4275b81c0b2275b81c0b0275381c0ae275381c0ad274b81c0ab274381c0aa273b81c0a9272b81c0a8272381c0a7271b81c0a62702945bea416ea905b6a316c28c5a8a3167a8c592a416029456ca71007a381c0da27fb81c0d7284381c0d4288381c0d128b381c0ce28eb81c0cb291381c0c9294381c0c6296b81c0c4299381c0c129b381c0bf29db81c0bd29fb81c0bb2a1b81c0ba2a3381c0b92a5381c0b82a6b81c0b72a8381c0b62a9b81c0b62ab381c0b62acb81c0b72adb81c0b72af381c0b82b0381c0b82b1381c0ba2b2381c0bb2b2b81c0bd2b3b81c0bf2b4381c0c12b4b81c0c32b4b81c0c52b5381c0c72b5b81c0ca2b5b81c0cc2b5b81c0ce2b5b81c0d12b5b81c0d32b5b81c0d62b5381c0d92b5381c0db2b4b81c0de2b43886cce61b2bac6c6f01b13d86befc1aec0c6b5091abc406a7191a6c91d0e07034ce873277381c0cb378b81c0c627a381c0c227bb81c0bf27d381c0bc27e381c0ba27fb81c0b8280b81c0b6282381c0b5283381c0b4284b81c0b3285b81c0b2286b81c0b2288381c0b1289381c0b128a381c0b128b381c0b228c381c0b228d381c0b328e381c0b328fb81c0b3291381c0b4294381c0b429a381c0b42a344e26e0702d0e9d178bb81c0b43aa46a34e0702d0eb31c8e381c0b43af47e3ee0702d0ec52190b81c0b43b348e46e0702d0ed32492381c0b43b649a4ce0702d0edf2793b81c0b43b94a652e0702d0eeb2a95381c0b43bc4b258e0702d0ef52d96b81c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13406 :=
  Segment.checked (readColumns 128 0x85b81c0924910ce14e0702452241384b81c090480fce0ee07023d1e3d382b81c08e470ece04e0702dd6e8d468e91fee0702d96c8c460e11f8e0702d96c8c460dd1eee07032d96b65b22d1636579381c0d7658d0dd4e0703759a333690c85bc32172381c031274b81c031276b81c031278b81c03027ab81c03027cb81c03127e381c03127fb81c031281381c032282b81c033284381c034285b81c035286b81c036287b81c037289381c03828a381c03a28b381c03c28bb81c03d28cb81c03f28db81c04128e381c04428eb81c04628fb81c048290381c04b290381c04e290381c05128fb81c05428eb81c05728db81c05b28cb81c05e28bb81c06228ab81c066289381c06a288381c06e286b81c073285b81c078284381c07c283381c081282381c086280b81c08c27fb81c09127e381c09727d381c09d27c381c0a327ab81c0aa279b81c0b1278381c0b8276b81c0c129c4add2e070330e7d1e19fc5c67f1219fc3467f0819f40c67cff19ebec678f819e3d8676f419d3c4672f019c3b866eed19b3ac66aea19a3a4664e8198b9c65ee7197398658e6195b94652e5193b9464ae4191b94640e518f394638e518cb9862ee618a39c622e7187ba0618e8184ba460cea180bb8401aec116eb005c0c01703085c0c417031c5c4e0703289c4e07033c9c4e0703509c0dd100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨112,120,304,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 12226 :=
  Segment.checked (readColumns 128 0x6db385bcc91703145c0c1171381c0be271b81c0bb271b81c0b9271b81c0b6271b81c0b4271b81c0b2271381c0b0271381c0af2702b45c0ac16faac5bcaa16e2a45b4a816c29c5aaa7168a9c598a71632a0578a910007a381c0db27fb81c0d7284381c0d4288381c0d128bb81c0ce28eb81c0cb291b81c0c8294381c0c5296b81c0c2299381c0c029bb81c0bd29db81c0bb29fb81c0b92a1b81c0b72a3b81c0b62a5b81c0b42a7381c0b32a8b81c0b32aa381c0b22abb81c0b22ad381c0b32ae381c0b32afb81c0b42b0b81c0b52b1b81c0b62b2b81c0b72b3b81c0b92b4381c0bb2b4b81c0bd2b5b81c0bf2b5b81c0c22b6381c0c42b6b81c0c62b6b81c0c92b7381c0cb2b7381c0ce2b7381c0d02b7381c0d32b6b81c0d62b6b81c0d82b6381c0db2b5b81c0de2b53886d2e61b43ac6ccf11b2bdc6c6fd1b04106bd0b1adc4c6af1c74381c0d23a8c9ddae070328e933378381c0c5379b81c0c027b381c0bd27c381c0ba27db81c0b727eb81c0b527fb81c0b3280b81c0b2281b81c0b1283381c0af284381c0af285381c0ae286381c0ad287381c0ad288381c0ad288b81c0ae289b81c0ae28ab81c0af28b381c0b028c381c0b028cb81c0b128db81c0b228f381c0b3291381c0b4295b81c0b52a54562ae0702d4ea5198cb81c0b63ac47238e0702dcebb1e8f381c0b73b0c8240e0702dcecb2291381c0b73b449248e0702e0ed92693381c0b83b7c9e4ee0702e0ee52994b81c0b83bacaa54e0702e0eef2b95b81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13911 :=
  Segment.checked (readColumns 128 0x83b81c09349918e0ce0702492444382b81c09148908e08e0702e1709048101204e0702e1708f478f9200e0702dd6e8e470f11fae0702dd6e8e470ed1f4e07033198b75ba351a3957b381c0cf658e0de2e0703619437375381c0dd660d8da43516e8d05c8e0700cc9d0e0700cc9d8e0700c89e0e0700c89e8e0700c89eee0700c89f4e0700c89fae0700cca00e0700cca06e0700d0a0ce0700d4a10e0700d8a16e0700dca1ae0700e0a1ee0700e4a22e0700eca26e0700f0a2ae0700f8a2ee070100a30e070108a34e070110a36e070118a38e070124a3ae07012ca3ce070138a3ce070144a3ae070150a3ae07015ca38e070168a36e070178a32e070188a2ee070198a28e0701a8a24e0701b8a1ee0701c8a1ae0701dca14e0701f0a0ee070200a0ae070218a04e07022ca00e0702409fae0702589f6e0702709f0e0702889ece0702a49e6e0702c09e0e0702e0a773076b81c0c13a0c8dd2e07032ce89191a2c4868b0d1a2c1c68b021a23f4688f91a1bd4686f21a13c0682ed1a0bac680e919fb9c67ce519eb90678e219db84672e019c38066ee070378a6ae070378a68e070374a64e070374a60e070374a5ee070370a5ae070370a54e070370a50e070370a4ce070370a48e070374a42e070374a3ee070374a38e070378a34e070378a2ee070378a28e018938061ee0186380612e0183384604e317eba4401c0de6c3309c0cc1703385c4e0703449c4e0703589c0dd100000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨120,128,288,304,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13601 :=
  Segment.checked (readColumns 128 0x1c6e07034c9cce0703389d0e0703289d4e07031c9d6e07030c9dae0703009dae0702f49dce0702e89dee0702dc9dee0702d49dee0702cc9dee0702c09dce0702b89dce0702b09dce0702a89dae0702a49d8e07029c9d6e0702949d4e0702909d2e0702889d0e0702849cee0702809cae07027c9c6e0702789c4e0702749c09c16ea6c5b69b16ba685a89a167a6459099160a6457698173381669a27c381c0d953280e04e070354a16e070348a24e07033ca32e070330a3ee070324a4ae070318a54e07030ca5ee070300a68e0702f4a70e0702eca7ae0702e0a82e0702d8a8ae0702d4a90e0702cca98e0702c8a9ee0702c8aa4e0702c4aaae0702c4ab0e0702c4ab4e0702c8abae0702c8abee0702ccac4e0702d0ac8e0702d4acae0702dcacee0702e8ad0e0702f0ad2e0702f8ad4e070300ad6e070308ad8e070314adae07031cadae070328adae070330adae07033cadae070344adae070350adae07035cad8e070364ad8e070370ad6e01b538c6d2e71b3bb06ccf11b23d86c4fc1b04086bd081adc406af1875381c0cf3a9485dee070320e992b79b81c0c337b381c0be27cb81c0bb27e381c0b827f381c0b6280b81c0b4281b81c0b2283381c0b0284b81c0af285b81c0ae287381c0ad288381c0ad289b81c0ac28ab81c0ac28c381c0ac28d381c0ac28e381c0ad28fb81c0ad291381c0ae293381c0af297381c0af29eb81c0af2a4c5228e0702c0ea1188c381c0b03aa46a34e0702c4eb31c8e381c0b13aec7a3ce0702c4ec12090381c0b13b248a44e0702c4ecf2391b81c0b13b54964ae0702c4edb2693381c0b13b84a250e0702c4ee72994b81c0b13bb4ae56e0702c8ef12c96381c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 14219 :=
  Segment.checked (readColumns 128 0x21ae07024d2646386381c09249110e16e0702452241384b81c090480fce10e07023d1e3e382b81c0b75ba391c3c481b81c0b75ba351a3a47fb81c0b75ba351a3947e381c0cb65ad96c8c460dd5eee070359accb65ad96c8b458d99e2e0703619635374b81c0de668d0da8331700cc5cae0700c89d2e0700c89dce0700c49e4e0700c49ece0700c49f2e0700c49fae0700c8a00e0700c8a06e0700cca0ce0700cca12e0700d0a18e0700d4a1ce0700d8a22e0700dca26e0700e4a2ce0700e8a30e0700f0a34e0700f8a38e070100a3ce070108a40e070110a44e070118a48e070120a4ae07012ca4ce070138a4ee070144a4ee070150a4ce07015ca46e070168a42e070178a3ce070184a38e070194a32e0701a4a2ae0701b4a24e0701c8a1ee0701d8a1ae0701eca14e070200a0ee070214a08e070228a02e0702409fee0702549f8e07026c9f2e0702889eee0702a0a79317a381c0af3a0ca1e2e0702dce892076b81c0c13a2c61d0e070334e8f101a3c2868d051a2c0468afd1a23e4686f61a1bcc684f11a0bbc680ed19fbac67cea19e3a0676e719d398672e519bb9066ce319a388664e2198b8465ee1196b84656e0194b8064ee0192b84644e119038463ae218db88630e318b38c626e418839061ae518539860ee71823a05feec1006bb105bac31703105c0c61703245c0cc171381c0d0271381c0d6200000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨120,128,288,304,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13300 :=
  Segment.checked (readColumns 128 0x703405c6e07032c9cae07031c9cce07030c9d0e0703009d2e0702f49d2e0702e89d2e0702e09d2e0702d89d2e0702cc9d2e0702c49d2e0702bc9d0e0702b49d0e0702ac9cee0702a89cce0702a09cae07029c9c8e0702989c4e0702909c0a316fa885bca116da845b2a016b27c5a69f167a785949e161a785789e15b2785cce05528c9f0e070364a06e070354a18e070348a26e07033ca34e070330a40e070324a4ce070318a56e070310a60e070304a6ae0702fca74e0702f0a7ce0702e8a84e0702e0a8ce0702dca94e0702d8a9ae0702d4aa0e0702d0aa8e0702ccaaee0702ccab2e0702ccab8e0702d0abee0702d0ac2e0702d4ac6e0702d8acae0702dcacee0702e4ad0e0702ecad4e0702f4ad6e0702fcad8e070304adae070310adce070318adce070320adee07032cadee070334adee070340adee070348adee070354adee070360adce070368adae070374ad8e01b5b906d4e91b4bb86cef31b33e06c8fe1b14106bf0a1ae4446b11a75b81c0cf3aa48de0e07031ce9d2d7a381c0c237bb81c0be27d381c0ba27eb81c0b7280381c0b5281381c0b3282b81c0b1284381c0af285381c0ae286b81c0ad287b81c0ac289381c0ab28ab81c0aa28bb81c0aa28d381c0aa28e381c0aa28f381c0ab290b81c0ab292381c0ac294381c0ad297b81c0ad29fb81c0ad2a5c562ae0702b8ea5198cb81c0af3abc6e36e0702bceb71d8eb81c0b03afc7e3ee0702c0ec72190b81c0b03b348e46e0702c4ed52592b81c0b13b6c9a4ce0702c4ee12894381c0b13b9ca652e0702c4eeb2a95381c0b13bc4b258e0702c8ef52d96b81c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 14142 :=
  Segment.checked (readColumns 128 0x21ae0702492443386381c09148904e16e070241203f384b81c08f478f4e0ee0702391c3b382b81c0b75ba351a3a481b81c0b65b231183847fb81c0b65b22d163647e381c0cb65ad96c8b458d55eee0703419634378b81c0d8650ccdd2e0703799a3236a0c45c030172b81c030274b81c02f276b81c02f278b81c02f27ab81c02f27cb81c02f27e381c02f27fb81c030281381c030282b81c031284381c032285b81c033286b81c034288381c035289381c03728a381c03828bb81c03a28cb81c03c28db81c03d28e381c04028f381c042290381c044290b81c046291b81c049292381c04c292381c04f291b81c052291381c055290381c05828f381c05c28e381c06028cb81c06428b381c06828a381c06c288b81c070287381c075286381c07a284b81c07e283b81c084282381c089281381c08e27fb81c09427eb81c09a27d381c0a127bb81c0a727ab81c0af29dcb9e4e0702dce812477381c0c03a1c71d2e070330e8b131a2c38689091a2414687011a13f4684fa1a0bdc680f519fbcc67ef119f3bc67aed19dbb0674ea19cba4670e819b39c66ae6199b94664e519839065ee4196b8c656e3194b8c64ee3192b8c646e319038c63ce318db90632e418b390628e5188b9461ce6185b98612e7182ba0602ec17d3cc59ec516c3085bac217030c5c0c51703205c0cb171381c0d0271381c0d5200000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨120,128,304,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 12013 :=
  Segment.checked (readColumns 128 0x6bb345b6c716f30c5bec01702f45c0ba1702dc5c0b51702cc5c0b11702c05beae16f2b45baab16daa85b2aa16baa45aaa81692a059ca8164aa0582aa15aab4401cae017b381c0da280b81c0d6284b81c0d3288b81c0d028c381c0cd28f381c0ca292381c0c7295381c0c4297b81c0c229a381c0bf29c381c0bd29eb81c0ba2a0b81c0b82a2b81c0b62a4381c0b52a6381c0b42a7b81c0b32a9b81c0b22ab381c0b22acb81c0b22adb81c0b22af381c0b22b0381c0b32b1b81c0b42b2b81c0b52b3b81c0b62b4381c0b82b5381c0ba2b5b81c0bc2b6381c0bf2b6b81c0c12b7381c0c32b7b81c0c52b7b81c0c82b7b81c0ca2b8381c0cd2b8381c0cf2b8381c0d22b7b81c0d52b7b81c0d82b7381c0db2b7381c0dd2b6b846d8e51b53a86d2f01b3bd86cafc1b1c0c6c30a1af4486b51b74b81c0d03ab495dae070324e9f2f78381c0c4379b81c0bf27b381c0bc27c381c0b927db81c0b627eb81c0b427fb81c0b3280b81c0b1281b81c0b0282b81c0af283b81c0ae284b81c0ad285b81c0ad286b81c0ac287b81c0ac288381c0ad289381c0ad289b81c0ae28ab81c0ae28b381c0af28c381c0b028cb81c0b128db81c0b228eb81c0b328fb81c0b429ecee4ae0702d4e9d329945e2ee0702d92ab1a8d381c0b63ad4763ae0702dcebf1f8fb81c0b73b1c8642e0702dcecf2391b81c0b83b54964ae0702e0edb2693381c0b83b84a250e0702e0ee72994b81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 14003 :=
  Segment.checked (readColumns 128 0x83b81c0954a928e0ee0702512848383381c09349914e08e0702e572924910d206e0702e5729148905202e0702e17090480fd1fee0702e1708f478f91f8e07033198b75ba391c3c57cb81c0cc6630984b75ba351a3a67ab81c0d4638e4de0e0703659038374381c0de660dcda63616f8d45c8e0700d09d0e0700d09d8e0700cc9e0e0700cc9e6e0700cc9ece0700cc9f4e0700cc9fae0700d09fee0700d0a04e0700d4a0ae0700d8a0ee0700d8a14e0700dca18e0700e4a1ce0700e8a20e0700eca24e0700f4a28e0700fca2ae070104a2ee07010ca30e070114a34e07011ca36e070124a38e070130a38e07013ca38e070148a38e070154a36e070160a34e07016ca32e07017ca30e070188a2ce070198a28e0701a8a22e0701b8a1ee0701cca18e0701dca14e0701f0a0ee070204a08e070218a04e0702309fee0702449fae07025c9f4e0702749f0e07028c9eae0702a89e4e0702c49dee0702e4a772d76381c0c23a0c85cee070338e89171a2c446890b1a2418689001a23f0686f81a1bd0684f11a13b8682ec1a03a867ee819f39867ae419e38c676e119d380672e019bb81c0de29b381c0dd29ab81c0dd299b81c0dc298b81c0dc298381c0db297381c0db296381c0db295381c0db294381c0db292b81c0db291b81c0dc290b81c0dc28f381c0dc28e381c0dd28cb81c0dd28bb81c0dd28a381c0de288b81c0de287380618e0184b8060ce01813805fee317cba4401c0db6d3489c0d1171381c0d4271381c0d8200000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨112,128,256,320,90112,98304⟩ := (cutB 288 (cutA 120 (cutB 272 (cutF 94208 b0_ok b1_ok) (cutF 94208 b2_ok b3_ok)) (cutB 272 (cutF 94208 b4_ok b5_ok) (cutF 94208 b6_ok b7_ok))) (cutA 120 (cutB 304 b8_ok b9_ok) (cutB 304 (cutF 94208 b10_ok b11_ok) b12_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
