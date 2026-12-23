import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
def b0 : Box := ⟨240,248,192,208,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14212 :=
  Segment.checked (readColumns 128 0x1fae0703609fae07034c9fae0703409fae0703309fce0703209fee0703149fee070308a00e0702fca02e0702f0a04e0702e4a04e0702d8a06e0702cca06e0702c0a06e0702b8a08e0702aca08e0702a0a08e070298a08e07028ca08e070284a08e07027ca08e070270a06e070268a06e070260a04e070258a04e070250a02e070248a00e0702449fce07023c9fae0702349f8e0702309f4e07022c9f2e0702249eee0702209eae07021c9e8e0702189e4e0702149e0e0702109dce0702109d8e07020c9d2e0702089cee0702089c8e0702049c4e0702049be8116da045ae8116920459881162a0457c821733816c8327c381c0d857214e06e0703514c88385b81c0d14f230e26e070338a32e07032ca3ee070320a4ae070318a56e07030ca60e070304a68e0702fca72e0702f4a7ae0702eca82e0702e4a8ae0702e0a92e0702dca9ae0702d8aa0e0702d8aa6e0702d4aace0702d4ab2e0702d4ab8e0702d4abee0702d8ac2e0702d8ac6e0702dcacce0702e0acee0702e8ad2e0702ecad6e0702f4ad8e0702fcadae070304adce07030cadee070314ae0e07031cae2e070324ae2e07032cae2e070334ae4e07033cae4e070344ae4e07034cae2e070354ae2e070360ae0e070368adee070370adee01b73886d8e61b5bac6d2f01b43d86ccfc1b1c0c6c30b73b81c0d43af449d6e07033ceb71977381c0cb3abc7de2e070324ea5267a381c0c73a64b9eee070314e7f3c7d381c0c337eb81c0c227fb81c0c0281381c0bf282381c0bd283b81c0bc284b81c0bb285b81c0b9286b81c0b7287b81c0b6289381c0b428a381c0b128b381c0af28cb81c0ac28e381c0a928fb81c0a6291b81c0a2294381c09d298b81c09929e381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13129 :=
  Segment.checked (readColumns 128 0x95381c0af579f4e54e0702b15878395381c0aa551cce52e0702a1506f394b81c0a6531ace50e0702914867393b81c0a25118ce4ce0702814060392381c09f4f974e46e0702753a5a390b81c09c4e15ce3ee070269345438eb81c0994c948e36e0702f178984c13d232e0702f178974b93522ce0702ed76964b12d226e0702ed76954a92521ee0702e974944a11d216e0703097445383b81c0c95c910e04e07033d744237e381c0d45e904deae070365803f375b81c0dd628f8d9c3d16b8f05c03c172381c03b274b81c03b276381c03b278381c03b27a381c03b27c381c03b27db81c03b27f381c03b281381c03c282b81c03d284381c03d285b81c03e287381c03f288b81c04128a381c04228b381c04328cb81c04528db81c04728f381c049290381c04b291381c04d291b81c04f292381c051292381c054291b81c057291381c05a290b81c05d28fb81c06028eb81c06428d381c06728bb81c06b28a381c06f288b81c073286b81c077285381c07b283b81c080282381c084280b81c08927f381c08e27e381c09427cb81c09927bb81c09f27ab81c0a5279381c0ab278381c0b2277381c0ba275b81c0c3273b81c0ce2008dc586371018d4306330918bc1c62b06188c1c400000000000000000000000000000000001c0d2171b81c0d0273381c0d0273b81c0d0274381c0d2274b81c0d527b3a9cae070364df6e617eb81c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨240,248,208,224,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14159 :=
  Segment.checked (readColumns 128 0x1e8e0703649e6e0703549e6e0703489e8e07033c9eae07032c9ece0703209eee0703149f0e0703089f2e0702fc9f4e0702f49f4e0702e89f6e0702dc9f8e0702d09f8e0702c89fae0702bc9fae0702b09fce0702a89fce07029c9fce0702949fce07028c9fce0702809fce0702789fce0702709fce0702689fae07025c9f8e0702589f6e0702509f6e0702489f2e0702449f0e07023c9eee0702389ece0702309e8e07022c9e6e0702289e2e0702249e0e0702209dce07021c9d8e0702189d4e0702149d0e0702109cce07020c9c6e07020c9c08216f2085b48216b2085a281165a045888115f2045cce05ba089f0e0703615e84381b81c0d453a18e16e0703454289389b81c0cd4ba40e34e070328a40e07031ca4ce070314a56e070308a60e0702fca6ae0702f4a74e0702e8a7ce0702e0a84e0702d8a8ce0702d0a94e0702cca9ce0702c8aa2e0702c4aa8e0702c0aaee0702c0ab4e0702c0abae0702c0ac0e0702c4ac6e0702c4acae0702c8acee0702ccad2e0702d0ad6e0702d8adae0702e0adce0702e8adee0702f0ae2e0702f8ae4e070300ae6e070308ae6e070310ae8e070318ae8e070324aeae07032caeae070334aeae070340aeae070348ae8e070350ae8e07035cae6e070364ae4e070370ae4e01b8b886dee71b73b06daf21b5be06d3001b3c21cce07034cec90f75381c0ce3b0c55dae070328ebd1a78381c0c73adc81e6e070314eaf267ab81c0c33a94b1f0e070304e99347d381c0bf37eb81c0be280381c0bd281381c0bb282b81c0ba283b81c0b9284b81c0b7285b81c0b6286b81c0b5287b81c0b3288b81c0b2289b81c0b028ab81c0af28bb81c0ad28cb81c0ab28db81c0a828f381c0a5291381c0a3292b81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13348 :=
  Segment.checked (readColumns 128 0x90381c098290381c093290b81c0b058200e42e0702b15877390b81c0a9549c8e42e07029d4e6d390381c0a5529a4e40e07028d466538fb81c0a150988e3ce07027d3e5e38eb81c09e4f16ce36e070271385838d381c0be5f26d365548c381c0bd5ea69345348b381c0bc5e2613050489b81c0bc5e25d2e4e488381c0bb5daa552964b13161ae0703016a4a385381c0c65a920e0ce07032d6e46380b81c0d05c914df6e070351784337ab81c0d95f908dd6e0703758a403668fc5ac3e16f8f85c8e0700f49d0e0700f49d6e0700f09dee0700f09e6e0700f09ece0700f09f2e0700f09fae0700f4a00e0700f4a06e0700f8a0ce0700f8a12e0700fca18e070100a1ee070104a24e07010ca28e070110a2ee070114a32e07011ca38e070124a3ce07012ca40e070134a44e07013ca48e070144a4ce070150a4ce07015ca4ae070164a48e070170a46e070180a42e07018ca3ee07019ca38e0701a8a30e0701b8a2ae0701c8a22e0701d8a1ae0701e8a14e0701fca0ce07020ca06e070220a00e0702349fae07024c9f6e0702609f0e0702789eae0702909e6e0702ac9e0e0702c89dce0702e49d6e0703089cce070338a5913196c3065908195c0c654ff194bf064ef91933dc64af5191bd0642f318f3cc638f318cbcc62ef418a3d4620f6185be4606ff10000000000000000000000000006eb605c0d5171b81c0d5271b81c0d7271381c0da278b9c5e8e01) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨240,248,192,208,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14078 :=
  Segment.checked (readColumns 128 0x1f8e0703609f6e0703509f6e0703409f6e0703309f8e0703249f8e0703149fae0703089fce0702fc9fee0702f09fee0702e4a00e0702dca00e0702d0a02e0702c4a02e0702b8a02e0702b0a02e0702a4a02e07029ca02e070290a02e070288a02e070280a02e070274a00e07026ca00e0702649fee07025c9fee0702549fce0702509fae0702489f6e0702409f4e07023c9f2e0702389eee0702309ece07022c9e8e0702289e4e0702249e2e0702209dee07021c9dae0702189d6e0702189d2e0702149cce0702109c8e0702109c4e07020c9be8316e20c5b08316a20c59c831642105828415da145cce059a189f0e0703615489381b81c0d450234e18e070344a26e070338a34e07032ca40e070320a4ce070318a58e070310a62e070308a6ce070300a74e0702f8a7ee0702f0a86e0702eca8ee0702e8a96e0702e4a9ce0702e0aa4e0702dcaaae0702dcab0e0702dcab6e0702dcabce0702dcac0e0702e0ac6e0702e0acae0702e4ad0e0702e8ad4e0702ecad6e0702f4adae0702fcadce070300adee070308ae2e070310ae4e070318ae4e070320ae6e070328ae6e070330ae8e070338ae8e070340ae8e070348ae8e070350ae8e070358ae6e070360ae6e070368ae4e070374ae2e01b838c6dee71b6bb06d8f21b53dc6d0fd1b34106c90c74381c0d43b0c4dd8e070338ebb1a77b81c0cb3ad481e4e070320eab277ab81c0c63a84b9f0e070310e8d3a7db81c0c237f381c0c1280381c0bf281b81c0bd283381c0bc284381c0bb285381c0b9286381c0b7287b81c0b6288b81c0b4289b81c0b228ab81c0b028c381c0ae28d381c0ab28eb81c0a8290381c0a5292381c0a1294b81c09d298381c09929db81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13086 :=
  Segment.checked (readColumns 128 0x254e0702bd5e7d395381c0ac561dce52e0702a55272394b81c0a7539b4e50e0702954a69394381c0a351998e4ee0702854262393381c0a05017ce48e0702793c5b391b81c09c4e160e42e07026d3655390381c09a4d14ce3ce070261305038db81c0bc5e25d2e4e48cb81c0bb5da592c4b48b381c0bb5da552a49489b81c0ba5d2512847487b81c0ba5d24d2645486381c0c35b90ce0ee0703256e42381381c0cf5c900df8e070351763f37ab81c0d85f8f4dd6e0703758a3c3668ec5ac3a16f8e85c8e0700e49d0e0700e49d8e0700e49e0e0700e09e6e0700e49eee0700e49f4e0700e49fae0700e4a02e0700e8a08e0700eca0ee0700eca14e0700f0a1ae0700f4a20e0700f8a24e070100a2ae070104a2ee07010ca34e070114a38e07011ca3ce070124a40e07012ca42e070134a44e070140a44e070148a42e070154a3ee070160a3ce07016ca38e070178a32e070188a2ee070194a28e0701a4a22e0701b4a1ce0701c4a16e0701d4a10e0701e8a0ae0701f8a06e07020ca00e0702209fce0702349f8e0702489f2e0702609eee0702789eae0702909e6e0702a89e2e0702c89dce0702e49d6e0703089cee070338800000000000000000000000000000000000000000001bed3171b81c0d0272b81c0d0273b81c0d1274381c0d2274381c0d527a3adcae070364df4e617db81c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨240,248,208,224,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14007 :=
  Segment.checked (readColumns 128 0x1e4e0703649e2e0703589e2e0703489e4e07033c9e6e0703309e8e0703249eae0703189ece07030c9eee0703009eee0702f49f0e0702e89f2e0702e09f2e0702d49f4e0702c89f4e0702c09f6e0702b49f6e0702ac9f6e0702a09f6e0702989f6e0702909f6e0702849f6e07027c9f6e0702749f4e07026c9f4e0702649f2e07025c9f0e0702549eee0702509ece0702489eae0702449e8e0702409e6e0702389e2e0702349e0e0702309dce07022c9d8e0702289d6e0702249d2e0702209cee07021c9cae0702189c6e0702189c08516f2145b48516ba105a68416721059084160a1057684173381668527cb81c0d855a1ce06e070351468b386381c0d04ba48e28e070334a36e070328a42e070320a4ee070314a58e070308a62e070300a6ce0702f8a76e0702f0a7ee0702e8a88e0702e0a90e0702d8a98e0702d4a9ee0702d0aa6e0702ccaace0702ccab2e0702c8ab8e0702c8abee0702c8ac4e0702ccac8e0702ccacee0702d0ad2e0702d4ad6e0702d8adae0702e0adee0702e8ae0e0702ecae4e0702f4ae6e0702fcae8e070304aeae07030caeae070314aece07031caeee070328aeee070330aeee070338aeee070340aeee07034caeee070354aece070360aece070368aeae070374ae8e01b9b8c6e4e81b83b46def31b6be86d7011b4c25cee07034cecf1075b81c0cd3b2459dce070324ec31c78b81c0c63aec85e8e070310eb5277b381c0c23aacb5f2e070300e9f357e381c0be37f381c0bd280b81c0bb281b81c0ba283381c0b8284381c0b7285b81c0b6286b81c0b4287b81c0b3288b81c0b2289b81c0b028a381c0af28b381c0ad28c381c0ab28d381c0a928eb81c0a7290381c0a4291381c0a2292b81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13059 :=
  Segment.checked (readColumns 128 0x242e070260a42e070258a42e0702c9649b4da3d1e83590b81c0ac562492477490b81c0a9549c4e42e0702994c6c390381c0a45219ce40e070289446338fb81c0a050180e3ce0702793c5c38eb81c09d4e964e38e07026d365638d381c0bd5ea69345448c381c0bd5ea65325148b381c0bc5e25d2e4e489b81c0bb5daa552964b131622e0702ed644a386b81c0c159120e14e0703196646383381c0cb5a910e02e0703416e4237e381c0d45d104deae0703657c40375b81c0dd620f8d983d16a8f05bc3c171b81c03b273b81c03b275b81c03a277381c03a279381c03a27ab81c03a27cb81c03a27e381c03a27fb81c03b281381c03c282b81c03c284381c03d285b81c03e287381c03f288381c040289b81c04228ab81c04328c381c04528d381c04728e381c04928f381c04b290381c04d291381c04f292381c052292381c055291b81c058290b81c05b290381c05e28eb81c06128db81c06528c381c06828ab81c06c289381c070287381c074285b81c079284381c07d282b81c082281381c087280381c08c27eb81c09127d381c09727c381c09d27b381c0a3279b81c0aa278b81c0b1277381c0b9275b81c0c2273b81c0ce2092c5464b1019242c64706191c0c645001903f863efc18ebec634fb18c3ec62afc188bf461900100000000000000000000000000000000703545c6e0703549c6e07035c9c4e0703689e0e7179ba5d2e02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨240,248,192,208,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13934 :=
  Segment.checked (readColumns 128 0x7d381c0d827d381c0d427cb81c0d027cb81c0cc27d381c0c927d381c0c627db81c0c327e381c0c027e381c0bd27eb81c0ba27eb81c0b727f381c0b427f381c0b227f381c0af27fb81c0ad27fb81c0aa27fb81c0a827fb81c0a527f381c0a327f381c0a127f381c09f27eb81c09d27eb81c09b27e381c09927e381c09727db81c09527cb81c09427c381c09227bb81c09127b381c08f27a381c08e279b81c08d278b81c08c277b81c08b276b81c08a276381c089275381c088274381c088273381c087271b81c0872702185bc8616da185b08616a2185a086165a185888715ea1c56e88173b815e8a27cb81c0d752238e08e07034ca1ae070340a28e070334a36e07032ca42e070320a4ee070318a5ae070310a64e070308a6ee070300a78e0702fca80e0702f4a88e0702f0a90e0702eca98e0702e8aa0e0702e8aa6e0702e4aaee0702e4ab4e0702e4abae0702e4ac0e0702e4ac4e0702e4acae0702e8acee0702ecad4e0702ecad8e0702f4adae0702f8adee070300ae0e070308ae4e07030cae6e070314ae8e07031caeae070324aeae07032caece070330aece070338aece070340aece070348aece070354aece07035caece070364aeae07036cae8e070374ae8e01b93906e2e81b83b46dcf31b6be06d6fe1b4c146cd0d74381c0d33b1c51d8e070338ec11b78381c0ca3ae485e6e07031ceb1287b381c0c53a9cbdf2e07030ce97397e381c0c137fb81c0bf281381c0be282381c0bc283b81c0bb284b81c0b9286381c0b8287381c0b6288381c0b4289381c0b228a381c0b128bb81c0ae28cb81c0ac28db81c0aa28f381c0a7290b81c0a4292381c0a0294b81c09c297b81c09929cb81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13119 :=
  Segment.checked (readColumns 128 0x254e0702bd5e7d394b81c0ac561dce52e0702a55271394b81c0a6531b0e50e0702914868394381c0a251190e4ee0702814060393381c09f4f974e4ae0702753a5a391b81c09c4e15ce44e0702693454390381c0994c944e3ce0702f178974b939238e0702ed76964b131232e0702ed76954a92522ce0702e974944a11d226e0702e9749349915220e0702f56a43386381c0c45a104e10e0703296a40381b81c0cf5b8f8dfae070351743d37b381c0d85f0ecdd6e070375883a3660e45aa3816f0e05c6e0700dc9cee0700dc9d6e0700dc9dee0700d89e4e0700d89ece0700dc9f2e0700dc9fae0700dca00e0700e0a06e0700e0a0ce0700e4a12e0700e8a18e0700eca1ee0700f0a22e0700f8a28e0700fca2ce070104a30e07010ca36e070114a3ae07011ca3ce070124a3ee07012ca3ee070138a3ee070140a3ce07014ca3ae070158a36e070164a32e070174a2ce070180a28e070190a22e07019ca1ee0701aca18e0701bca12e0701d0a0ee0701e0a08e0701f4a04e070208a00e07021c9fce0702309f6e0702449f2e07025c9eee0702749eae07028c9e6e0702a89e2e0702c49dee0702e49d8e0703089d0e070334800000000000000000000000000000000000000000001bad4171381c0d0272381c0d0273381c0d1273b81c0d2273b81c0d5278bb5c8e070364df0e617d381c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨240,248,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13856 :=
  Segment.checked (readColumns 128 0x1e0e0703649dee0703589dee0703489e0e07033c9e2e0703309e4e0703249e6e0703189e8e07030c9eae0703009eae0702f89ece0702ec9eee0702e09eee0702d89eee0702cc9f0e0702c49f0e0702b89f0e0702b09f0e0702a89f0e07029c9f0e0702949f0e07028c9f0e0702849f0e0702789eee0702709eee0702689ece0702649eae07025c9e8e0702589e6e0702509e4e07024c9e2e0702449dee0702409dce07023c9d8e0702389d6e0702349d2e0702309d0e07022c9cce0702289c8e0702249c4e0702249c08816ea205b48716ba1c5a687167a1c5948716221c57a8815ba205cee0582249f2e07035d4c8c382381c0d34d250e1ae070340a2ae070334a38e070328a44e070320a50e070314a5ae07030ca66e070304a70e0702fca78e0702f4a82e0702eca8ae0702e4a92e0702e0a9ae0702dcaa2e0702d8aa8e0702d4ab0e0702d4ab6e0702d4abce0702d0ac2e0702d0ac8e0702d4acce0702d4ad2e0702d8ad6e0702d8adae0702e0adee0702e4ae2e0702ecae4e0702f4ae8e0702fcaeae070300aece070308aeee070310af0e070318af0e070320af2e070328af2e070334af2e07033caf2e070344af2e07034caf2e070358af0e070360af0e07036caeee070374aece01bab906e8e91b9bbc6e2f51b83ec6dd021b6429cee07034ced31175b81c0cd3b345ddee070324ec71d79381c0c63b0489eae07030ceb9287bb81c0c13ac4b9f4e0702fcea5367eb81c0bd37fb81c0bc281381c0ba282b81c0b9283b81c0b7285381c0b6286381c0b4287381c0b3288381c0b2289381c0b028a381c0af28b381c0ad28c381c0ab28d381c0a928e381c0a728f381c0a5290b81c0a3291b81c0a0293381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12718 :=
  Segment.checked (readColumns 128 0x242e070264a44e07025ca44e070254a44e0702b15892491dd244e0702a1508c461c1242e0702954a6a390b81c0a351998e40e070285426238fb81c09f4f978e3ce0702793c5b38eb81c09c4e160e38e0702f97c9b4d955234e0702f57a994c949230e0702f178aa55261304f58b381c0bc5e2a954974b935628e0702dd5e4a388b81c0bd57120e1ce0703095e46385381c0c758910e0ce07032d6642380b81c0d05b100df8e070351723f37ab81c0d85e8f4dd6e070375863c3660ec5a83a16e8e45c4e0700e49cce0700e09d4e0700e09dce0700e09e2e0700e09e8e0700e09f0e0700e09f6e0700e09fce0700e4a02e0700e4a08e0700e8a0ee0700eca14e0700f0a1ae0700f4a1ee0700f8a24e070100a28e070104a2ce07010ca30e070114a34e07011ca38e070124a3ce07012ca40e070138a42e070140a42e07014ca40e070158a3ce070164a38e070170a34e070180a30e07018ca2ae07019ca24e0701aca1ee0701bca18e0701cca12e0701dca0ee0701f0a08e070204a04e0702189fee07022c9fae0702409f4e0702589f0e0702709ece0702889e8e0702a49e2e0702c09dee0702e09d8e0703049cee07033480000022b0e18ac2c62709100000000000000000000000000000000000000703585c4e0703589c6e07035c9c4e0703689dee8178ba1d0e02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨240,244,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13591 :=
  Segment.checked (readColumns 128 0x79b81c0d8279381c0d4279381c0d1279381c0ce279b81c0cb279b81c0c827a381c0c527a381c0c227ab81c0c027ab81c0bd27b381c0ba27b381c0b827b381c0b527bb81c0b327bb81c0b027bb81c0ae27bb81c0ac27bb81c0a927bb81c0a727b381c0a527b381c0a327b381c0a127ab81c09f27ab81c09d27a381c09b279b81c099279381c098278b81c096278381c095277b81c094277381c092276b81c091275b81c090275381c08f274381c08e273b81c08d272b81c08c271b81c08b271381c08b2702285ba8a16da245b08916aa245a489167a2459489162a245808915ca285e2e070361608c37f381c0d253240e10e07033ca22e070330a30e070324a3ee07031ca4ae070314a54e07030ca60e070308a6ae070300a74e0702fca7ce0702f8a86e0702f4a8ee0702f0a96e0702f0a9ee0702ecaa4e0702ecaace0702ecab2e0702ecab8e0702ecabee0702f0ac4e0702f0acae0702f4ad0e0702f8ad4e0702fcad8e070300adce070304ae0e07030cae4e070310ae6e070314ae8e07031caeae070324aece070328aeee070330af0e070334af0e07033caf2e070344af2e07034caf2e070350af2e070358af0e070360af0e070368af0e070370aeee070378aece01bab906e8e91b93b46e2f21b7bdc6dafd1b5c19cae070360ed10f75b81c0d03b2c59dee07032cec51d79381c0c83af491e8e070314eb52b7bb81c0c33aa4cdf4e070304e93407eb81c0bf380381c0bd281381c0bc282b81c0ba283b81c0b9285381c0b7286381c0b5287381c0b4288b81c0b2289b81c0b128a381c0af28b381c0ae28c381c0ac28d381c0aa28e381c0a828fb81c0a6290b81c0a4292381c0a1293b81c09f295b81c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12963 :=
  Segment.checked (readColumns 128 0x246e07024ca46e07023ca46e0702b15892491dd246e0702a1508c461c1246e0702954a6a391381c0a351994e44e0702854261390b81c09f4f978e40e0702753a5a38fb81c09c4e15ce3ce0702f57a9a4d151238e0702f57a994c945236e0702f178974b939232e0702ed76964b12d22ee0702ed76a8542552a4958a381c0b45811ce24e0702ed5e44387381c0c158108e16e0703156440383b81c0ca5a0fce04e0703396e3d37eb81c0d35d8f0dece07035d803a376381c0dc638e4da23816d0dc5c036172381c036274381c035276381c035277b81c035279381c03527b381c03527cb81c03527e381c03627fb81c036281381c037282b81c038283b81c039285381c03a286b81c03b287b81c03c289381c03e28a381c03f28b381c04128c381c04328db81c04528eb81c04728fb81c04928fb81c04c28f381c04e28e381c05128db81c05428cb81c05828bb81c05b28a381c05e289381c062288381c066286b81c06a285b81c06e284b81c072283381c077282381c07c281381c081280381c08627f381c08b27e381c09027db81c09627cb81c09c27bb81c0a227ab81c0a927a381c0b0279381c0b8277b81c0c1275381c0cd20000000000000000000000000000000000000000000000703545c4e0703509c6e0703549c8e07035c9c6e0703689e4e5179b81c0dc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨244,248,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13598 :=
  Segment.checked (readColumns 128 0x1e4e0703649e0e0703589e0e0703489e0e07033c9e2e0703309e4e0703249e4e0703189e6e07030c9e8e0703049e8e0702f89eae0702ec9eae0702e49eae0702d89ece0702d09ece0702c49ece0702bc9ece0702b09ece0702a89ece0702a09ece0702989eae07028c9eae0702849eae07027c9e8e0702749e8e07026c9e6e0702689e4e0702609e2e07025c9e0e0702549dee0702509dce0702489dae0702449d8e0702409d4e07023c9d2e0702389cee0702349cce0702309c8e07022c9c4e07022c9c08a16f2245b88916ca245ac88169a205a08816622058e8816122057889173b81c0dd5a228df4e070351548d382b81c0d04fa4ce1ce070334a2ae070328a38e070320a46e070318a50e070310a5ce070308a66e070300a70e0702fca7ae0702f8a82e0702f4a8ce0702f0a94e0702eca9ce0702ecaa2e0702e8aaae0702e8ab0e0702e8ab6e0702ecabee0702ecac2e0702ecac8e0702f0acee0702f4ad2e0702f8ad8e0702fcadce070300ae0e070304ae2e07030cae6e070310ae8e070318aece07031caeee070324aeee070328af0e070330af2e070338af2e07033caf4e070344af4e07034caf4e070354af2e07035caf2e070364af2e07036caf0e070374aeee01bb3886eae61ba3a86e6ef1b8bd06defa1b6c046d70a74b81c0d23b4449dae070334ecb1978381c0c93b1481e6e070318ebd277b381c0c43accb9f2e070308ea7367db81c0c037f381c0be280b81c0bc281b81c0bb283381c0b9284381c0b8285b81c0b6286b81c0b4287b81c0b3288b81c0b1289b81c0b028ab81c0ae28bb81c0ad28cb81c0ab28db81c0a928eb81c0a728fb81c0a4290b81c0a2292381c09f293b81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12866 :=
  Segment.checked (readColumns 128 0x91b81c098291b81c097291b81c097291b81c095431e4e46e0702a1508c461bd244e0702954a88441a9244e07028d468442195242e0702854261390381c09f4f974e3ee0702753a5938f381c0be5f26d365648eb81c0bd5ea69345348db81c0bc5e2a954984c141632e0702f178aa5525d2e4e58bb81c0bb5dac964ae572a552964b12de2ae0702d95849389b81c0bb56918e20e0703015c44386381c0c458108e12e0703216440382381c0cd5a8fcdfee070345723d37cb81c0d55e8f0de2e070369863a3668e45ac3816f0dc5c4e0700dc9cce0700d89d4e0700d89dae0700d89e2e0700d89e8e0700d89eee0700d89f4e0700d89fae0700d8a00e0700dca06e0700e0a0ce0700e4a10e0700e8a16e0700eca1ce0700f0a20e0700f4a24e0700fca2ae070100a2ee070108a32e070110a36e070118a3ae070120a3ee07012ca3ee070134a3ce070140a38e07014ca34e070158a30e070168a2ce070174a28e070184a22e070190a1ee0701a0a18e0701b0a14e0701c4a10e0701d4a0ae0701e8a06e0701fca02e0702109fee0702249fae0702389f6e0702509f4e0702689f0e0702809ece0702989e8e0702b49e4e0702d49e0e0702f49d8e0703209c6e07036480000000000000000000000000000000000000000000001c0d6171381c0d5271b81c0d7271b81c0d92773a1c0dd279381c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨240,248,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 14069 :=
  Segment.checked (readColumns 128 0x73381c0dc273b81c0d8274381c0d5275381c0d2275b81c0cf276381c0cc276b81c0ca277b81c0c7278381c0c4278b81c0c1279381c0bf279b81c0bc279b81c0b927a381c0b727ab81c0b427b381c0b127b381c0af27bb81c0ac27bb81c0aa27bb81c0a727c381c0a527c381c0a327c381c0a027c381c09e27c381c09c27bb81c09a27b381c09827b381c09627ab81c09527a381c093279b81c092279381c090278b81c08f278381c08d277381c08c276b81c08b275b81c08a275381c089274381c088273381c087272381c086271381c08526fa145b88416ca105aa8316820c5948316220c57a831733816c8327c381c0d857214e06e0703514e86386381c0d150a24e26e070335368c38d381c0ca290381c0c7293381c0c4296381c0c1298b81c0bd29b381c0bb29d381c0b829fb81c0b52a1b81c0b32a3b81c0b12a5b81c0af2a7381c0ae2a9381c0ac2aab81c0ac2ac381c0ab2ae381c0ab2af381c0ab2b0b81c0ab2b2381c0ac2b3381c0ad2b4b81c0ae2b5b81c0af2b6381c0b12b7381c0b32b8381c0b52b8b81c0b72b9b81c0b92ba381c0bb2bab81c0be2bab81c0c02bb381c0c22bbb81c0c52bbb81c0c72bbb81c0ca2bc381c0cc2bbb81c0cf2bbb81c0d12bbb81c0d42bbb81c0d72bb381c0da2bab81c0dc2ba3806e6e31b93a46e2ef1b7bd86dcfe1b6415cce07034ced50c74b81c0cc3b3c45dae070320ec91777b81c0c53b1471e4e070308ebd217ab81c0c03adc99eee0702f8eaf2b7cb81c0bd3a94c5f8e0702ece953a7f381c0ba380b81c0b9281b81c0b8282b81c0b7283b81c0b5285381c0b4286381c0b3287381c0b2288381c0b1288b81c0b0289b81c0ae28a381c0ad28b381c0ac28bb81c0ab28cb81c0a928db81c0a728e381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13496 :=
  Segment.checked (readColumns 128 0x8d381c0a428d381c0a428d381c0a428d381c0a428d381c0a428d381c0a5461dce34e070295287038d381c0a54d1ace32e070291406738cb81c0c160ac964a25118d630e07030180b058281406058bb81c0c0602c160a85427d3e5d68ab81c0ae56168e28e0702cd5657389381c0b856150e20e0702f15a52387381c0c05713ce16e070315604d384381c0c95912ce08e0703356849380381c0d15b91cdf4e070355744637a381c0d95f910dd6e07037588433661085aa4116f1005c6e0700fc9cce0700fc9d4e0700f89dce0700f89e2e0700f89e8e0700f89f0e0700f89f6e0700f89fce0700f8a02e0700fca08e070100a0ee070100a14e070104a1ae070108a1ee07010ca24e070114a28e070118a2ee070120a32e070128a36e07012ca3ae070134a40e07013ca44e070148a46e070150a48e07015ca4ae070168a4ae070170a4ae07017ca4ae07018ca46e070198a40e0701a8a3ae0701b4a32e0701c4a2ae0701d4a22e0701e8a1ae0701f8a12e07020ca0ae070220a04e0702349fee0702489f8e07025c9f2e0702749ece07028c9e6e0702a89e2e0702c49dce0702e4a5b2375381c0c2399461cce070338e690e19a420667021993f4664f9198bd4660f2197bbc65ced1963b0656ea194ba464ee819339c648e719139c640e618f398636e618cb9c62ce718a3a0622e91873a8616ec183bb8604f1100000000000000000000007036c5c0dc100) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨240,248,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13892 :=
  Segment.checked (readColumns 128 0x1cae0703709cce0703649cee0703589d2e07034c9d4e0703409d6e0703349d8e0703289dae07031c9dce0703149dee0703089e0e0702fc9e0e0702f49e2e0702e89e4e0702e09e4e0702d49e6e0702c89e6e0702c09e8e0702b89e8e0702ac9e8e0702a49eae0702989eae0702909eae0702889eae0702809e8e0702749e8e0702709e6e0702689e4e0702609e4e07025c9e2e0702549e0e0702509dee0702489dce0702449d8e07023c9d6e0702389d4e0702349d0e0702309cce07022c9cae0702289c6e0702249c08816fa205b88716ca1c5aa86168a1859a86163a185808615d2185cce059a1c9f0e0703615488381b81c0d45122ce18e070341329138a381c0cd28db81c0ca290b81c0c7293b81c0c4296b81c0c1299381c0bf29bb81c0bc29e381c0ba2a0381c0b72a2381c0b52a4381c0b32a6381c0b22a8381c0b02aa381c0af2abb81c0af2ad381c0ae2aeb81c0ae2b0381c0ae2b1b81c0ae2b3381c0ae2b4381c0af2b5b81c0b02b6b81c0b12b7381c0b32b8381c0b52b9381c0b72b9b81c0b92bab81c0bb2bb381c0bd2bbb81c0bf2bc381c0c12bc381c0c32bcb81c0c62bcb81c0c82bd381c0cb2bd381c0cd2bd381c0d02bd381c0d22bcb81c0d52bcb81c0d82bc381c0da2bc381c0dd2bbb806ece51baba86e6f01b93dc6e0ff1b7419cce070348ed90d75381c0cc3b4c4ddae070320ecf1878381c0c43b2475e6e070304ec3227ab81c0bf3aec9df0e0702f4eb32d7db81c0bc3aa4cdfae0702e8e9b3b7fb81c0b9381381c0b8282381c0b6283b81c0b5284b81c0b4285b81c0b3286b81c0b2287b81c0b0288b81c0af289b81c0ae28ab81c0ad28b381c0ab28c381c0aa28cb81c0a928db81c0a728e381c0a628eb81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13120 :=
  Segment.checked (readColumns 128 0x8db81c0a228db81c0a328db81c0a328db81c0a428db81c0a428db81c0a5441d8e36e0702951e6f38d381c0a64a9a8e34e07029d326538cb81c0a94e988e30e0702ad405e38bb81c0ae5196ce2ce0702c54a5838a381c0b553954e24e0702e55052388381c0bd55140e1ce070305584d385b81c0c55712ce10e0703256049382381c0cd5911ce00e0703456a4537db81c0d55c910de8e0703657c42375b81c0dd61904d984016a0fc5ba3e171381c03d273381c03d274b81c03c276b81c03c278381c03c27a381c03c27bb81c03c27d381c03c27eb81c03c280381c03d281b81c03d283381c03e284b81c03f285b81c040287381c041288381c043289b81c04428ab81c04628bb81c04728d381c04928e381c04b28f381c04e28fb81c050290b81c052290b81c055291381c058291381c05b291381c05e290b81c06128f381c06428e381c06828c381c06c28ab81c070288b81c074287381c078285b81c07d283b81c081282381c086280b81c08b27f381c09127e381c09627cb81c09c27b381c0a227a381c0a9278b81c0b0277381c0b8275b81c0c1294c81cee070334e5f13197c3465f0819740c65cfe196be8658f7195bd0654f21943c464ef0192bb8646ee1913b4640ed18f3b0638ec18cbb062eed18a3b4624ee187bbc616f1183bcc604f710000000000000000000000007036c5c0dc100) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨240,248,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13872 :=
  Segment.checked (readColumns 128 0x1c0da17035c5c4e0703509c6e0703449cae0703389cce07032c9cee0703209d0e0703149d2e07030c9d4e0703009d6e0702f49d8e0702ec9dae0702e09dae0702d49dce0702cc9dee0702c09dee0702b49e0e0702ac9e0e0702a49e2e0702989e2e0702909e2e0702849e2e07027c9e0e0702749e0e0702709e0e0702689dee0702609dce0702589dae0702549dae07024c9d8e0702489d4e0702409d2e07023c9d0e0702389cee0702309cae07022c9c6e0702289c4e0702249c08816ea205b48716ba185a686167a1859285161a1457a851733816a8527c381c0d856a1ce06e0703514a89385b81c0d14fa2ce26e070338a34e070328a40e07031ca4ce07030ca58e070300a62e0702f0a6ce0702e4a76e0702d4a7ee0702c8a88e0702c0a90e0702b4a96e0702aca9ee0702a4aa6e0702a0aace07029cab2e07029cab8e070298abee070298ac4e07029cacae07029cacee0702a0ad4e0702a4ad8e0702acadce0702b4ae0e0702bcae2e0702c4ae6e0702ccae8e0702d4aeae0702dcaeee0702e8aeee0702f0af0e0702fcaf2e070304af2e070310af4e070318af4e070324af4e070330af4e07033caf4e070344af4e070350af2e07035caf2e070368af0e070374aeee11bb3986eaed1b9bd06e4fc1b8411cae070348edd0a74b81c0cb3b643dd8e070318ed51477b81c0c33b3c61e4e070300ec91d7ab81c0bd3b0c85eee0702ecebd257d381c0b93ad4a9f8e0702e0ead2f7f381c0b73a84d600e0702d8e8d4081381c0b5382b81c0b4283b81c0b3284b81c0b2285381c0b1286381c0b0287381c0af288381c0ae289381c0ad289b81c0ac28ab81c0ab28b381c0aa28bb81c0a928c381c0a928cb81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13652 :=
  Segment.checked (readColumns 128 0x8bb81c0a828b381c0a928b381c0aa28ab81c0ab28ab81c0ac28ab81c0ad28ab81c0ae28a381c0af439d8e28e0702c51c6f389b81c0b3499a8e26e0702d12e66389381c0b64d988e22e0702e53c5f388381c0bb5096ce1ce0702f94859386b81c0c153958e16e0703115253384381c0c756144e0ae07032d5e4f381381c0ce59134dfce0703496a4b37cb81c0d55c924de6e0703657c47375381c0dd62118d984416a10c5b842171381c042272b81c041274b81c040276381c040277b81c040279b81c04027b381c04027cb81c04027e381c04027fb81c041281381c041282381c042283b81c043285381c043286381c045287b81c046288b81c04728a381c04928b381c04a28c381c04c28d381c04e28e381c05028f381c052290381c055290b81c057290b81c05a291381c05d291381c060291381c063291381c066290b81c06a290381c06d28eb81c07128cb81c07528a381c079288381c07e286381c082284381c087282381c08c280381c09127eb81c09727d381c09d27bb81c0a327a381c0a9278b81c0b1298c95dce0702e4e6b1c75381c0c239c451cce070338e730b19cc14670ff19c3e466ef419b3c066ced19aba8668e8199b98664e419838c65ee1196b80658e0195380652e070378a4ee070374a4ae070374a46e070374a42e070374a3ee070370a3ae070370a36e070374a32e070374a2ee070374a28e070374a22e070378a1ce0185b80610e1182b8c602e417eb985f2e91000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨240,248,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13664 :=
  Segment.checked (readColumns 128 0x703605c0d5171381c0d2271b81c0cf272381c0cc272b81c0ca273381c0c7273b81c0c4273b81c0c1274381c0bf274b81c0bc275381c0b9275381c0b7275b81c0b4276381c0b2276381c0af276b81c0ad276b81c0aa276b81c0a8276b81c0a6277381c0a3276b81c0a1276b81c0a0276b81c09e276381c09c275b81c09a275b81c099275381c097274b81c096274381c094273b81c093273381c091272b81c090271b81c08f271381c08e2702345bc8c16e22c5b48a16ba285a689167a2459689162a2057e8815ca205cce058a249f0e070361508b381b81c0d44fa38e18e070340a28e070334a36e070328a42e07031ca4ee070310a5ae070304a64e0702f4a6ee0702e8a78e0702e0a82e0702d4a8ae0702cca92e0702c0a9ae0702b8aa2e0702b4aa8e0702acab0e0702a8ab6e0702a8abce0702a4ac2e0702a4ac8e0702a4acee0702a8ad2e0702a8ad8e0702acadce0702b4ae0e0702bcae4e0702c0ae6e0702c8aeae0702d0aece0702dcaf0e0702e4af2e0702ecaf4e0702f4af4e070300af6e070308af8e070314af8e07031caf8e070328af8e070334af8e07033caf8e070348af8e070354af6e070360af6e07036caf4e070378af2e21bc39c6eeee1bb3d46e8fd1b9415cce070348ee10b75381c0cb3b7441dae070318ed91578381c0c23b4c69e6e0702fcecf1e7ab81c0bd3b248df0e0702e8ec1277db81c0b93ae4b1fae0702dceb1317fb81c0b63a9cde04e0702d4e914282381c0b4383381c0b3284381c0b2285381c0b1286381c0b0287381c0af288381c0ae289381c0ad28a381c0ac28ab81c0ab28bb81c0aa28c381c0a828cb81c0a728d381c0a728d381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13385 :=
  Segment.checked (readColumns 128 0x232e070298a30e07029ca2ee0702a0a2ee0702a4a2ce0702a8a2ce0702b0a2ce0702b4a2ae0702b9087538ab81c0b0459b4e28e0702c92068389b81c0b44a190e26e0702d93060389381c0b84d974e20e0702ed3e59387b81c0be51158e1ae0703054854385b81c0c453944e12e07031d544f383381c0ca56934e04e070339604a37f381c0d15a124df4e0703557047379b81c0d95e914dd6e07037586443659085a64116d9005c03f172b81c03f274381c03e275b81c03e277b81c03e279381c03e27ab81c03e27c381c03e27db81c03e27f381c03e280b81c03f281b81c040283381c040284b81c041285b81c042287381c044288381c045289381c04728a381c04828b381c04a28c381c04c28d381c04e28e381c05028f381c05328f381c05528fb81c05828fb81c05b28fb81c05e28f381c06128f381c06428e381c06828db81c06b28c381c06f28a381c073288b81c078286b81c07c284b81c081283381c086281b81c08b280381c09027eb81c09627d381c09c27bb81c0a227a381c0a9278b81c0b0277381c0b8296c95d6e070304e671973b81c0cd39ac3c66b0919ac0c668fe19a3e4666f5199bc8664ef198bb0660ea197ba465ae7196398654e5194b9064ee3193388648e1191384640e118f380638e018d380630e018b384628e1188b8461ce2185b8c610e5182b98602e817eba85f0ee10000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨240,248,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13715 :=
  Segment.checked (readColumns 128 0x1c8e0703709cae0703649cce0703589cee07034c9d0e0703409d2e0703389d4e07032c9d6e0703209d8e0703189dae07030c9dce0703009dce0702f89dee0702ec9dee0702e49e0e0702d89e0e0702d09e2e0702c49e2e0702bc9e2e0702b49e2e0702a89e2e0702a09e2e0702989e2e0702909e2e0702849e2e07027c9e2e0702789e0e0702709dee0702689dce0702649dae07025c9d8e0702589d6e0702509d4e07024c9d2e0702489d0e0702449cce07023c9cae0702389c6e0702349c08d1702305ba8b16da285b08a16aa285a489166a2459089161a245788915b2245cee057a2c9f2e07035d4a8e382381c0d3286b81c0d028ab81c0cd28e381c0ca291381c0c7294381c0c4297381c0c2299b81c0bf29c381c0bd29eb81c0bb2a1381c0b92a3381c0b72a5381c0b52a7381c0b42a9381c0b32aab81c0b22acb81c0b12ae381c0b02afb81c0b02b1381c0b02b2b81c0b02b4381c0b02b5381c0b12b6381c0b22b7b81c0b32b8381c0b52b9381c0b62ba381c0b82bab81c0ba2bbb81c0bc2bc381c0be2bcb81c0c02bd381c0c22bdb81c0c42bdb81c0c72be381c0c92be381c0cb2be381c0ce2be381c0d02be381c0d32be381c0d62bdb81c0d82bdb81c0db2bd381c0de2bcb846f0e61bbbac6ecf11ba3e06e5001b841dcee070348edd0e75b81c0cc3b6451dce07031ced31978b81c0c43b3479e8e070304ec7237b381c0bf3b04a5f2e0702f4eb72e7e381c0bb3ab4d1fce0702e4e9f3c80b81c0b8381b81c0b7283381c0b5284381c0b4285381c0b3286b81c0b1287b81c0b0288b81c0af289b81c0ad28ab81c0ac28b381c0ab28c381c0aa28cb81c0a828db81c0a728e381c0a628f381c0a428fb81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12781 :=
  Segment.checked (readColumns 128 0x23ae070284a38e070288a38e070288a38e07028ca38e07028ca38e070291067638db81c0a5459b8e36e07029d226838d381c0a84a990e32e0702a9326038cb81c0ac4e170e2ee0702bd3e5938b381c0b250958e2ae0702d94653389b81c0b952940e22e0702f54e4e387381c0c15492ce16e0703155849384381c0c95711ce0ae0703316245380381c0d05a10cdf6e070351704237a381c0d85e900dd6e070375863f3658f45a63c16e0f05c03b172b81c03a274b81c03a276381c03a278381c039279b81c03927b381c03a27cb81c03a27e381c03a27fb81c03b281381c03b282b81c03c284381c03d285381c03e286b81c03f287b81c041288b81c04228a381c04428b381c04528c381c04728d381c04928e381c04c28eb81c04e28fb81c05028fb81c05328fb81c05628fb81c05928fb81c05c28eb81c05f28db81c06328c381c06628ab81c06a289381c06e287b81c072286381c077284b81c07b283381c080281b81c085280b81c08a27f381c09027e381c09527cb81c09b27bb81c0a127a381c0a8279381c0af277b81c0b8276381c0c1273b81c0cd292c7465314194c386530919441465101193bf464cfb192be0648f71913d8640f518fbd063af418dbcc630f318b3d0626f4188bd461af6184be0608fc10000000000000000000000000007036c5c0dc100) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨240,248,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13447 :=
  Segment.checked (readColumns 128 0x6fb5c5c0d41703445c4e0703389c6e07032c9c8e0703209c8e0703189cae07030c9cce0703049cce0702f89cee0702ec9d0e0702e49d0e0702d89d2e0702d09d2e0702c49d2e0702bc9d4e0702b09d4e0702a89d4e0702a09d4e0702989d4e0702909d2e0702889d2e0702809d0e0702789d0e0702749cee07026c9cce0702689cae0702609cae07025c9c8e0702549c4e0702509c0931702485bc9116e2405b48f16c2385aa8d16923459e8d165a3058c8c160a305768c15aa305cee056a349f2e07035d4491382381c0d3286b81c0d028ab81c0cd28e381c0ca291381c0c7294381c0c4297381c0c129a381c0be29cb81c0bc29f381c0b92a1381c0b72a3381c0b52a5b81c0b32a7b81c0b12a9381c0af2ab381c0ae2acb81c0ad2aeb81c0ad2b0381c0ac2b1b81c0ac2b3381c0ac2b4b81c0ac2b5b81c0ad2b7381c0ad2b8381c0af2b9381c0b02ba381c0b22bab81c0b42bbb81c0b62bc381c0b82bd381c0ba2bdb81c0bc2be381c0bf2beb81c0c12beb81c0c32bf381c0c62bf381c0c82bf381c0cb2bf381c0ce2bf381c0d02bf381c0d32bf381c0d62bf381c0d92beb81c0dc2be3806f6e31bd3a06f2ef1bc3d86ecfe1bac19cce070344ee70c75381c0cb3b8449dae070318edd1778381c0c23b646de6e0702fced3207b381c0bc3b3491f2e0702e8ec5297db81c0b83afcb9fce0702d8eb53380381c0b53aace606e0702d0e954482b81c0b3383b81c0b1284b81c0b0286381c0af287381c0ae288381c0ad289381c0ac289b81c0ab28ab81c0aa28bb81c0a928c381c0a828d381c0a728db81c0a628e381c0a528e381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13099 :=
  Segment.checked (readColumns 128 0x8d381c0a528cb81c0a628cb81c0a728c381c0a828c381c0a928bb81c0aa28bb81c0ac28b381c0ad401d0e2ce0702bd106b38ab81c0b147198e28e0702cd2462389b81c0b54b178e24e0702e1325b388b81c0bb4e15ce1ee0702f53e54386b81c0c051148e16e07030d4a4f384b81c0c754134e0ce070329564a381b81c0cd57920dfee070345644637d381c0d55b914de8e0703617843375b81c0dd61104d94401690fc5b43e1700f45c8e0700f49cee0700f09d6e0700f09dce0700ec9e2e0700ec9e8e0700ec9eee0700ec9f4e0700f09fae0700f0a00e0700f4a04e0700f4a0ae0700f8a0ee0700fca14e070100a18e070108a1ce07010ca22e070114a26e070118a2ae070120a2ee070128a30e070130a34e070138a36e070144a38e070150a38e070158a38e070164a38e070170a36e07017ca34e07018ca32e070198a2ee0701a8a2ae0701b8a22e0701c8a1ce0701d8a16e0701eca10e0701fca0ae070210a04e0702249fee07023c9fae0702549f4e07026c9eee0702849eae0702a09e4e0702bc9dee0702dc9d8e070304a552273b81c0cd3984546630e198c20661031983f8660fa197bd865cf41973c4658ef195bb8654ec194bac64eea1933a4648e819139c642e718fb9863ae618db98632e518bb9462ae6189b98620e618739c616e8183ba4608eb1803b45f4f11000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨240,244,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 14267 :=
  Segment.checked (readColumns 128 0x75381c0da275381c0d7275b81c0d4275b81c0d1276381c0ce276b81c0cb276b81c0c9277381c0c6277b81c0c4277b81c0c1278381c0bf278381c0bc278381c0ba278b81c0b7278b81c0b5278b81c0b2278b81c0b0278b81c0ae278b81c0ac278b81c0aa278b81c0a7278b81c0a5278b81c0a3278381c0a1278381c09f277b81c09e277381c09c276b81c09b276b81c099276381c098275b81c096275381c095274381c094273b81c092273381c091272381c090271b81c08f2702385c08d16f2345b88c16ca2c5ae8b16a22c5a28a166a285928a162a2857e8a15ca285e2e070361608c37f381c0d254238e12e0703393c92388b81c0cb28cb81c0c8290381c0c5293381c0c3296381c0c0298b81c0be29bb81c0bc29e381c0b92a0381c0b72a2b81c0b62a4b81c0b42a6b81c0b32a8b81c0b12aab81c0b12ac381c0b02ae381c0af2afb81c0af2b1381c0af2b2b81c0af2b4381c0af2b5381c0b02b6b81c0b12b7b81c0b22b8b81c0b32b9b81c0b52bab81c0b62bbb81c0b82bc381c0ba2bcb81c0bb2bdb81c0bd2be381c0bf2be381c0c22beb81c0c42bf381c0c62bf381c0c82bf381c0cb2bfb81c0cd2bf381c0d02bf381c0d32bf381c0d52bf381c0d82beb81c0db2be381c0de2bdb846f4e61bcbac6f0f01bb3dc6eaff72b81c0d73b9c1dd6e070334ee30d77b81c0c83b744de4e07030ced9187ab81c0c03b4c75f0e0702f4ecd227db81c0bb3b1c9dfae0702e4ebf2d80381c0b73ad4ca04e0702d8ea93982b81c0b4383b81c0b3285381c0b2286381c0b0287381c0af288b81c0ae289b81c0ac28ab81c0ab28bb81c0aa28c381c0a928d381c0a828db81c0a728eb81c0a628f381c0a4290381c0a3290b81c0a2291381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13424 :=
  Segment.checked (readColumns 128 0x240e070274a40e070274a40e070274a40e070274a40e070271107238fb81c09b489ace3ee07028d46944a2150a6658fb81c0a150a09046248f381c09f4f978e3ae0702fd7e9d4e969238e0702f97c9c4e15d236e0702f57aac56269345458d381c0bd5eaad56994c945630e0702f178aa5525d2e4e58b381c0bb5dac964ae572a552964b131e28e0702dd5c49388b81c0bc5711ce1ce0703056045385b81c0c55910ce0ee0703256a41381381c0ce5c0fcdfae070349763e37b381c0d6600f0dd8e07036d8e3b3680e85b23916f8e05c8e0700e09cee0700dc9d6e0700dc9dee0700dc9e4e0700d89eae0700d89f0e0700dc9f8e0700dc9fee0700dca02e0700e0a08e0700e4a0ee0700e4a14e0700e8a18e0700eca1ee0700f4a22e0700f8a26e070100a2ae070104a2ee07010ca32e070114a36e07011ca3ae070124a3ce070130a3ee070138a40e070144a40e070150a40e07015ca40e070168a3ce070174a38e070184a32e070194a2ee0701a0a28e0701b0a22e0701c4a1ce0701d4a16e0701e8a12e0701f8a0ce07020ca06e070224a02e0702389fee0702509f8e0702689f4e0702809f0e07029c9eae0702b89e4e0702dc9dee0703009d4e070330a5315194c3c6530b19441864f03193c0064cfe192bf0646fa1913e4640f918f3e0638f818d3dc630f718b3e0626f81883e461afb1843f840000000000000000000000000001c0d81703605c0db1075381c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨244,248,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 14282 :=
  Segment.checked (readColumns 128 0x74381c0db274381c0d8274b81c0d5275381c0d2275b81c0cf275b81c0cc276381c0ca276b81c0c7276b81c0c5277381c0c2277381c0bf277b81c0bd277b81c0ba278381c0b8278381c0b6278381c0b3278381c0b1278381c0af278b81c0ad278381c0aa278381c0a8278381c0a6278381c0a4278381c0a2277b81c0a0277b81c09e277381c09d276b81c09b276381c099275b81c098275b81c097274b81c095274381c094273b81c093273381c091272381c090271b81c08f271381c08e2702345bc8d16e2305b48b16ba2c5aa8a16922859e8a165a2858c8a160a285768a173b81c0dd5a228df4e070351568c382b81c0d05123ce1ce070330a2ce070324a3ae070318a48e070310a54e070304a5ee0702fca6ae0702f0a74e0702e8a7ee0702e0a86e0702d8a90e0702d0a98e0702ccaa0e0702c4aa8e0702c0aaee0702bcab6e0702bcabce0702bcac2e0702b8ac8e0702b8acee0702bcad4e0702bcad8e0702c0adee0702c0ae2e0702c8ae6e0702ccaeae0702d4aece0702d8af0e0702e0af2e0702e8af6e0702f0af8e0702f8afae070300afae070308afce070310afee07031cafee070324afee070330afee070338afee070344afee07034cafee070358afce070364afce070370afae01be38c6f6e81bcbb46f0f31bbbe86eb0374b81c0d13b9c29dae070328ee31078381c0c53b7455e6e070304ed91a7b381c0be3b4c7df2e0702f0ecd247e381c0b93b14a5fee0702e0ebd2e80b81c0b63ad4d208e0702d4ea93a83381c0b3384b81c0b2285b81c0b1286b81c0af287b81c0ae289381c0ad28a381c0ac28b381c0aa28bb81c0a928cb81c0a828d381c0a728e381c0a628eb81c0a528f381c0a3290381c0a2290b81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13347 :=
  Segment.checked (readColumns 128 0x23ee07027ca3ee07027ca3ee07027ca3ee07027ca3ee070280a3ee0702810c7138fb81c0a0471a8e3ce070281286538f381c0a04d184e3ae070301809f4f975238e0702fd7eae572994c9d4e969a36e0702f97cad56a91489b4d959a34e0702f57aac5628d469a4d14da30e0702b9505038bb81c0b254938e2ae0702dd544b389381c0bb56124e1ee0703015c47386381c0c458114e12e0703216443382381c0cc5a904dfee070341723f37cb81c0d55f0f8de2e070365863c3660ec5aa3a16e8e45c4e0700e49cae0700e09d2e0700e09dae0700dc9e0e0700dc9e6e0700dc9eee0700dc9f4e0700dc9fae0700e0a00e0700e0a06e0700e4a0ae0700e8a10e0700e8a16e0700eca1ae0700f4a1ee0700f8a24e0700fca28e070104a2ce07010ca30e070114a34e07011ca36e070124a3ae07012ca3ce070138a3ee070140a3ee07014ca40e070158a40e070164a3ee070170a3ae070180a36e07018ca30e07019ca2ae0701aca24e0701bca20e0701cca1ae0701e0a14e0701f0a0ee070204a0ae070218a04e070230a00e0702449fae07025c9f6e0702749f0e0702909ece0702ac9e6e0702cc9e0e0702f09d8e07031ca4f1971b81c0d9394c406530c194c1c65103193c0064cfe192bf0648fa191be4642f81903dc63cf618e3d8634f618c3d862af61893dc620f81863e4610fc10000000000000000000000000000703685c0da1703745d2e01) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨240,248,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 13235 :=
  Segment.checked (readColumns 128 0x1bad716fb4c5c0d01703345c0cb171381c0c8271381c0c5271b81c0c3272381c0c0272381c0bd272381c0bb272b81c0b8272b81c0b6273381c0b4273381c0b1273381c0af273381c0ad273381c0aa273381c0a8273381c0a6273381c0a4272b81c0a3272b81c0a1272381c09f271b81c09e271b81c09c271381c09b2702685c09816f25c5ba9616da545b49416c24c5ac9216a2445a291167244594901632405829015e24056c901582445cee0703794c9437cb81c0d7282381c0d3286b81c0cf28ab81c0cc28eb81c0ca291b81c0c7295381c0c4297b81c0c129ab81c0bf29d381c0bd29fb81c0ba2a1b81c0b82a4381c0b62a6381c0b52a8381c0b32aa381c0b22ac381c0b12adb81c0b02af381c0af2b1381c0ae2b2b81c0ae2b4381c0ae2b5381c0ae2b6b81c0af2b7b81c0af2b9381c0b12ba381c0b22bb381c0b42bbb81c0b62bcb81c0b72bd381c0b92be381c0bb2beb81c0bd2bf381c0c02bfb81c0c22bfb81c0c42c0381c0c72c0381c0c92c0b81c0cc2c0b81c0ce2c0b81c0d12c0381c0d42c0381c0d72c0381c0d92bfb81c0dc2bf3806fce41beba86f6f01bd3dc6f2ff1bbc1dcee070344eeb0d75b81c0ca3b9c4ddce070314ee11878b81c0c13b7475e8e0702f8ed7217bb81c0bb3b4499f4e0702e4ecb2a7e381c0b73b0cbdfee0702d8eb93481381c0b43abcee08e0702cce9b4583381c0b1384b81c0b0285b81c0af286b81c0ae287b81c0ad288b81c0ac289b81c0ab28ab81c0aa28bb81c0a828cb81c0a728d381c0a628db81c0a528eb81c0a428eb81c0a328f381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 12788 :=
  Segment.checked (readColumns 128 0x8e381c0a328db81c0a428d381c0a528d381c0a628cb81c0a828c381c0a928c381c0ab28bb81c0ac3e9c8e2ce0702b90c6a38b381c0b045990e2ae0702c91e6038a381c0b549970e26e0702dd2e58388b81c0ba4d154e20e0702f53a52387381c0c050140e18e07030d464d384b81c0c65392ce0ce0703295448381b81c0cd56918dfee070345624437d381c0d45a908de8e0703617641375b81c0dd608fcd923e1688f45b23c1700ec5c6e0700e89cee0700e89d4e0700e89dae0700e49e0e0700e49e6e0700e49ece0700e49f2e0700e89f8e0700e89fee0700eca02e0700eca08e0700f0a0ce0700f4a12e0700f8a16e070100a1ae070104a1ee07010ca22e070110a26e070118a2ae070120a2ce070128a30e070134a32e07013ca32e070148a32e070150a32e07015ca32e070168a30e070178a2ee070184a2ce070194a28e0701a0a24e0701b0a1ee0701c0a18e0701d4a14e0701e4a0ee0701f8a08e07020ca04e0702209fee0702389fae07024c9f4e0702649f0e0702809eae07029c9e6e0702b89e0e0702d89d8e0703009cee070330a4d1e1954546570f195c2465704195c00656fc1953e4652f71943d464ef31933c864af0191bbc644ee1903b863eed18ebb0636ec18cbb062eeb18abac626ec188bb061cec1863b4612ee182bbc602f21000000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨240,248,192,256,81920,98304⟩ := (cutB 224 (cutF 90112 (cutF 86016 (cutB 208 b0_ok b1_ok) (cutB 208 b2_ok b3_ok)) (cutF 94208 (cutB 208 b4_ok b5_ok) (cutA 244 b6_ok b7_ok))) (cutF 90112 (cutB 240 (cutF 86016 b8_ok b9_ok) (cutF 86016 b10_ok b11_ok)) (cutF 94208 (cutB 240 b12_ok b13_ok) (cutB 240 (cutA 244 b14_ok b15_ok) b16_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
