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
def b0 : Box := ⟨248,256,192,208,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14235 :=
  Segment.checked (readColumns 128 0x7dbb5dae070370df4e07035c9f4e0703489f4e07033c9f4e07032c9f6e0703209f8e0703109fae0703049fce0702f89fee0702ec9fee0702e0a00e0702d4a02e0702c8a02e0702c0a04e0702b4a04e0702a8a04e0702a0a06e070294a06e07028ca06e070280a04e070278a04e070270a04e070264a04e07025ca02e070254a00e07024c9fee0702449fce0702409fae0702389f8e0702349f6e07022c9f2e0702289f0e0702249ece0702209e8e0702189e6e0702149e2e0702109dee0702109dae07020c9d6e0702089d0e0702049cce0702049c8e0702009c08016f2005b48016b2005a2801652005868015ea005d8e070375688237d381c0d756210e0ae07034d4a86386b81c0d04ea2ce28e070334a36e070328a42e07031ca4ee070314a58e070308a62e070300a6ce0702f4a74e0702eca7ce0702e8a86e0702e0a8ce0702dca94e0702d4a9ce0702d4aa2e0702d0aa8e0702d0aaee0702ccab4e0702ccabae0702d0ac0e0702d0ac4e0702d4acae0702d8acee0702dcad2e0702e0ad4e0702e8ad8e0702f0adae0702f8adee0702fcae0e070304ae2e07030cae4e070314ae4e07031cae6e070328ae6e070330ae6e070338ae6e070340ae6e070348ae6e070350ae6e07035cae4e070364ae2e07036cae0e070378adee01b73946daea1b5bbc6d4f51b43ec6cd0370370ac70a74381c0d33b0c45d6e070338ebd1777381c0cb3ad475e2e070320ead237a381c0c63a8ca9eee070310e97327cb81c0c337e381c0c127fb81c0c0280b81c0be282381c0bd283381c0bb284381c0ba285381c0b8286b81c0b7287b81c0b5288b81c0b3289b81c0b128ab81c0af28bb81c0ac28d381c0a928eb81c0a6290381c0a2292381c09d295381c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13173 :=
  Segment.checked (readColumns 128 0x94381c08f294b81c086294381c0af579f8e50e0702b15877394381c0a9549c8e4ee07029d4e6e393b81c0a5529a4e4ce07028d4666392b81c0a150988e48e070281405f391381c09e4f170e40e0702753a5938fb81c09b4d958e3ae070269345338d381c0bd5ea65325148c381c0bc5e261304f48ab81c0bb5da592c4c489381c0bb5da552a4a487381c0bf5b920e14e0703196c46383381c0cb5b914e02e070341724337db81c0d55e108de6e0703658040374381c0de630fcd9e3e16c0f45c03d172b81c03c274b81c03c276381c03c278381c03c27a381c03c27bb81c03c27db81c03c27f381c03c280b81c03d282381c03e284381c03e285b81c03f286b81c040288381c041289b81c04328b381c04428c381c04628db81c04828eb81c04928fb81c04b291381c04d291b81c050292381c052292381c055292381c058291b81c05b291381c05e290381c06128f381c06428db81c06828c381c06c28a381c06f288b81c073287381c078285381c07c283b81c080282381c085280b81c08a27f381c08f27db81c09527cb81c09a27b381c0a027a381c0a6279381c0ad277b81c0b4276b81c0bc275381c0c5272b81c0d12090c506410f18fc2c63d0718ec106370218cc0062f00189c0461d0310000000000000000000000000000000000703505c8e07034c9cce07034c9cee0703509d2e07035c9eaea75395cae07036d1f4e31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨248,256,192,208,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14102 :=
  Segment.checked (readColumns 128 0x1f2ec76381c0dc37cb81c0d727c381c0d227c381c0cf27c381c0cb27cb81c0c827d381c0c527db81c0c127e381c0be27e381c0bb27eb81c0b927f381c0b627f381c0b327fb81c0b027fb81c0ae280381c0ab280381c0a8280381c0a6280381c0a4280381c0a1280381c09f27fb81c09d27fb81c09b27fb81c09827f381c09627eb81c09427e381c09327db81c09127d381c09027cb81c08e27c381c08d27b381c08c27ab81c08a279b81c089278b81c088278381c087277381c086276381c085275381c085274381c084273381c083271b81c0832702085bc8216da085ae8216920859a82163a085808315ca0c5d8e070375628537db81c0d754a20e0ae07034d408c387381c0d028ab81c0cd28e381c0ca291381c0c7294381c0c5296b81c0c3299381c0c029bb81c0be29e381c0bd2a0381c0bb2a2381c0ba2a4381c0b82a6381c0b72a7b81c0b72a9b81c0b62ab381c0b62acb81c0b52ae381c0b62afb81c0b62b1381c0b62b2381c0b72b3b81c0b72b4b81c0b82b5b81c0ba2b6b81c0bc2b7381c0bd2b8381c0bf2b8b81c0c12b9381c0c32b9b81c0c42ba381c0c62ba381c0c82bab81c0ca2bab81c0cd2bb381c0cf2bb381c0d12bb381c0d32bab81c0d52bab81c0d72ba381c0da2ba381c0dc2b9b81c0de2b93846e2e61b83ac6dcf01b63d86d6fc1b4411c4e070370ecd0b74381c0d23b1c49d8e070338ec11877b81c0ca3aec79e4e070320eb3247ab81c0c53aa4adf0e07030ce9d337d381c0c237eb81c0c0280381c0be281b81c0bd282b81c0bb283b81c0ba285381c0b8286381c0b7287381c0b5288381c0b4289381c0b228a381c0b028b381c0ad28cb81c0ab28db81c0a828f381c0a5290b81c0a1292381c09d295381c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13002 :=
  Segment.checked (readColumns 128 0x250e070244a50e07022ca50e0702c1607f394381c0ac561dce50e0702a55271393b81c0a6531b0e4ee0702914868393381c0a251190e4ae0702854261392381c09f4f974e44e0702753a5a390b81c09c4e15ce3ee070269345438eb81c0bd5ea65325248db81c0bc5e261304f48c381c0bc5e25d2e4d48ab81c0bb5da552a4a489381c0ba5d2d96cb158a9d4e944a121e1ee0703056646385b81c0c65a114e0ce07032d6a43380b81c0d05c104df6e070355764037a381c0d95f8f8dd0e0703798a3d3670f05ae3b1700ec5c8e0700e89d0e0700e89d8e0700e89dee0700e89e6e0700e89ece0700e89f4e0700e89fae0700e8a00e0700eca06e0700eca0ce0700f0a12e0700f4a18e0700f8a1ee0700fca24e070104a28e070108a2ee070110a32e070118a38e07011ca3ce070124a40e070130a42e070138a44e070140a44e07014ca42e070158a40e070164a3ce070170a38e07017ca34e07018ca2ee070198a28e0701a8a22e0701b8a1ce0701c8a16e0701d8a10e0701e8a0ce0701fca06e070210a00e0702249fce0702389f6e07024c9f2e0702649eee07027c9e8e0702949e4e0702b09e0e0702cc9dce0702ec9d6e0703109cce0703448000000000000000000000000000000000000000000001c0d5171b81c0d3272b81c0d3273b81c0d4274381c0d7279ba5d2e673391c8e07036d5f0e31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨248,256,208,224,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14189 :=
  Segment.checked (readColumns 128 0x78ba1d0e070374ddae0703609dae0703509dee0703449e0e0703389e4e07032c9e6e0703209e8e0703149eae0703089ece0702fc9eee0702f09f0e0702e49f2e0702d89f4e0702d09f6e0702c49f6e0702b89f8e0702b09f8e0702a49f8e07029c9f8e0702909fae0702889fae0702809fae0702749f8e07026c9f8e0702649f8e07025c9f6e0702549f4e07024c9f2e0702489f0e0702409eee07023c9ece0702349eae0702309e6e0702289e4e0702249e0e0702209dce07021c9dae0702189d6e0702149d2e0702109cee07020c9cae07020c9c4e0702089c08216ea045b28116aa045a0811652045868115e2045d8e0703756a8137db81c0d756a0ce0ae07034d4e85386b81c0d050220e2ae0703352e8e38db81c0ca290b81c0c7293b81c0c4296381c0c1299381c0be29b381c0bb29db81c0b929fb81c0b72a1b81c0b52a3b81c0b32a5b81c0b12a7b81c0b02a9381c0af2ab381c0af2acb81c0af2ae381c0ae2af381c0af2b0b81c0af2b2381c0af2b3381c0b02b4381c0b12b5381c0b32b6381c0b52b7381c0b72b7b81c0b92b8b81c0bb2b9381c0bd2b9b81c0bf2ba381c0c12bab81c0c32bab81c0c52bb381c0c82bb381c0ca2bb381c0cc2bb381c0cf2bb381c0d12bb381c0d42bab81c0d62bab81c0d92ba381c0db2b9b81c0de2b93846e2e61b83ac6def21b6be06d70070370ad30873b81c0d23b3439d4e070334ec91476b81c0c93b0c65e0e070318ebd1e79b81c0c43ad491eae070308ead297c381c0c03a8cbdf4e0702fce93387eb81c0bd37fb81c0bc281381c0bb282381c0b9283b81c0b8284b81c0b7285b81c0b5286b81c0b4287b81c0b3288b81c0b1289381c0b028a381c0ae28b381c0ac28c381c0aa28d381c0a828e381c0a528fb81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13299 :=
  Segment.checked (readColumns 128 0x8f381c0a028fb81c09f28fb81c09f290381c09e290381c09c290381c0ac5627d3e92491dd640e0702a5528d469c523ee0702994c6c38fb81c0a4521a0e3ce070289446438eb81c0a050180e38e070301809f4f975234e0702fd7e9d4e969232e0702f97c9c4e15d22ee0702f97cad56a6d365558ab81c0bd5eaad56994c949624e0702e56250387b81c0bf58934e18e070311624b384b81c0c859924e0ae0703356a48380381c0d15c118df4e0703557644379b81c0da5f90cdd0e0703798c423671005ae401700fc5c8e0700f89d0e0700f89d6e0700f49dee0700f49e4e0700f49ece0700f49f2e0700f49f8e0700f8a00e0700f8a06e0700fca0ce0700fca12e070100a16e070104a1ce070108a22e07010ca28e070114a2ce070118a30e070120a36e070128a3ae070130a3ee070138a42e070140a48e070148a4ae070154a4ce07015ca4ce070168a4ae070174a46e070180a44e070190a3ee07019ca38e0701aca32e0701bca2ae0701cca22e0701dca1ce0701eca14e070200a0ce070210a06e070224a00e0702389fae0702509f4e0702649eee07027c9eae0702949e4e0702b09e0e0702cc9dae0702ec9d4e070310a551b72b81c0d1396c4065b0a196414657001953f0652f91943d864ef4192bc8648f11913c0640f018ebc0636f018c3c062cf1189bc861ef3185bd860afa10000000000000000000000000006f36c5c4e0703609c6e0703649c4e0703709e0e31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨248,256,208,224,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14038 :=
  Segment.checked (readColumns 128 0x1dee773b81c0dd375b81c0d8276381c0d5276b81c0d1277b81c0ce278381c0cb278b81c0c8279381c0c5279b81c0c227a381c0bf27ab81c0bc27b381c0ba27bb81c0b727c381c0b427c381c0b227cb81c0af27cb81c0ad27cb81c0aa27d381c0a827d381c0a527d381c0a327d381c0a127d381c09f27cb81c09c27cb81c09a27cb81c09827c381c09727bb81c09527b381c09327ab81c09227a381c090279b81c08f278b81c08e278381c08c277b81c08b276b81c08a275b81c089275381c088274381c087273381c086272381c086271381c0852702105ba8416ca105ac83168a0c5988316320c5808315ca105d8e070375628537db81c0d754a1ce0ae07034d4489387381c0cf4c240e2ae070330a38e070324a44e07031ca50e070310a5ce070304a66e0702fca70e0702f4a78e0702e8a82e0702e0a8ae0702dca92e0702d4a9ae0702d0aa0e0702ccaa8e0702c8aaee0702c4ab4e0702c4abae0702c4ac0e0702c4ac6e0702c4acce0702c8ad0e0702c8ad4e0702ccad8e0702d4adce0702d8ae0e0702e0ae2e0702e8ae6e0702f0ae8e0702f8aeae070300aece070308aeee070310af0e070318af0e070324af0e07032caf0e070334af2e07033caf0e070348af0e070350af0e07035caeee070364aeee070370aece01bab886e8e71b93b46e2f31b7be46db0170370ad70973b81c0d23b4c3dd6e070330ecd1577381c0c83b2469e2e070318ec1207a381c0c33aec95ece070304eb32a7cb81c0bf3aa4c5f6e0702f8e9b397f381c0bc380b81c0bb281b81c0ba283381c0b8284381c0b7285381c0b5286381c0b4287381c0b3288381c0b1289381c0b028a381c0ae28b381c0ad28bb81c0ab28cb81c0a928db81c0a628eb81c0a4290381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12974 :=
  Segment.checked (readColumns 128 0x23ee07027ca40e07027ca40e07027ca40e070278a40e070278a40e0702751a77390381c0a854269348c461c1640e0702954a88441a923ee07028d466638f381c0a150988e3ae070281405f38e381c0bf5fa793c5b48db81c0be5f2b55a9c4e161632e0702f97cad56a6d365558bb81c0bd5ead56aac56269345368ab81c0b656140e26e0702ed5a4e388381c0c05712ce1ae0703115e49384b81c0c85891ce0ae0703356646380381c0d15b110df4e0703557442379b81c0d95f104dd0e0703798a403668f85ac3e16f8f45c6e0700f09cee0700f09d4e0700ec9dce0700ec9e4e0700ec9eae0700ec9f0e0700ec9f6e0700f09fee0700f0a04e0700f4a0ae0700f4a0ee0700f8a14e0700fca1ae070100a20e070104a24e07010ca2ae070110a2ee070118a32e070120a36e070128a3ce070130a40e070138a42e070140a46e07014ca46e070158a46e070160a44e07016ca40e07017ca3ce070188a36e070198a30e0701a4a2ae0701b4a24e0701c4a1ee0701d4a16e0701e8a10e0701f8a0ae07020ca04e0702209fee0702349fae0702489f4e0702609f0e0702789eae0702909e6e0702ac9e0e0702c89dce0702e89d4e0703109cae070344a4b18193c4464d0c192c2064b03192400646fd190bec640f918f3e0638f818d3dc62ef818a3e0622fa1863f06090210000000000000000000000000000000703605c4e0703649c4e0703709e0e31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨248,256,192,208,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13967 :=
  Segment.checked (readColumns 128 0x1f0ec76381c0dc37bb81c0d727b381c0d327b381c0cf27b381c0cb27bb81c0c827c381c0c527cb81c0c227d381c0bf27d381c0bc27db81c0b927e381c0b627e381c0b427eb81c0b127eb81c0ae27eb81c0ac27eb81c0a927eb81c0a727eb81c0a527eb81c0a227eb81c0a027eb81c09e27e381c09c27e381c09a27db81c09827d381c09627cb81c09427c381c09327bb81c09127b381c09027ab81c08f279b81c08d279381c08c278381c08b277381c08a276b81c089275b81c088274b81c087273b81c087272b81c086271b81c0862702145bc8516d2145ae85169a1459e85164a145868515e21856c87176381c0dc56a24df6e070359468d383381c0d2287381c0cf28b381c0cc28eb81c0ca291b81c0c7294b81c0c5297381c0c3299b81c0c129c381c0bf29eb81c0be2a0b81c0bc2a3381c0bb2a5381c0ba2a6b81c0b92a8b81c0b82aab81c0b82ac381c0b72adb81c0b72af381c0b72b0b81c0b82b2381c0b82b3381c0b82b4b81c0b92b5b81c0ba2b6b81c0bb2b7b81c0bd2b8381c0bf2b9381c0c02b9b81c0c22ba381c0c42bab81c0c62bb381c0c72bbb81c0c92bbb81c0cb2bc381c0cd2bc381c0cf2bc381c0d12bc381c0d42bc381c0d62bbb81c0d82bbb81c0da2bb381c0dd2bab806e8e21b9b9c6e4ec1b8bc46def71b6bf46d70571381c0dc3b4c31d2e070348ecd1376b81c0cd3b1c65e0e070328ec11f79b81c0c73ae499ece070314eaf2c7cb81c0c33a94cdf8e070304e8b417f381c0bf380b81c0bd282381c0bc283381c0ba284b81c0b9285b81c0b7286b81c0b5287b81c0b4288b81c0b2289b81c0b028b381c0ae28c381c0ac28d381c0a928e381c0a728fb81c0a3291381c0a0292b81c09c295381c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13027 :=
  Segment.checked (readColumns 128 0x250e070248a50e07023ca50e0702c56282394381c0ac561dce50e0702a15070393b81c0a6531ace4ee0702914867393381c0a25118ce4ae070281405f392381c09e4f170e44e0702713858390b81c09b4d954e3ee070269345338eb81c0bc5e261305048db81c0bc5e25d2e4d48c381c0bb5da592c4b48ab81c0bb5dac964a8542552a49689381c0bb58118e1ee0703056044385b81c0c75910ce0ee07032d6841380b81c0d05b0fcdf6e070355743e37a381c0d95f0f0dd2e0703798a3b3668e85ac3916f8e45c6e0700e09cee0700e09d6e0700e09dee0700dc9e4e0700dc9ece0700e09f2e0700e09f8e0700e09fee0700e4a04e0700e4a0ae0700e8a10e0700eca16e0700f0a1ce0700f4a22e0700fca26e070100a2ae070108a30e070110a34e070114a38e07011ca3ce070128a3ee070130a40e070138a40e070144a3ee070150a3ae07015ca36e070168a32e070174a2ee070184a28e070190a24e0701a0a1ee0701b0a18e0701c0a14e0701d4a0ee0701e4a08e0701f8a04e070208a00e07021c9fae0702349f6e0702489f2e0702609eee0702789eae0702909e6e0702ac9e2e0702c89dce0702e89d6e0703109cce0703448000000000000000000000000000000000000000000001bcd6171381c0d3272b81c0d3273381c0d4273b81c0d7278ba1c8e07036cdeee31) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨248,256,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13900 :=
  Segment.checked (readColumns 128 0x7739dcee070374dd2e0703609d6e0703549d8e0703449dce0703389dee07032c9e0e0703209e2e0703149e4e07030c9e6e0703009e6e0702f49e8e0702e89eae0702e09eae0702d49ece0702cc9ece0702c09ece0702b89eee0702ac9eee0702a49eee07029c9eee0702909eee0702889eee0702809ece0702789ece0702709ece0702689eae0702609e8e0702589e6e0702549e4e07024c9e2e0702489dee0702449dce07023c9dae0702389d6e0702349d4e0702309d0e07022c9cee0702289cae0702249c6e0702249c08816fa1c5b88716ca1c5ac8616921859c861642185848615e21c56c87176381c0dc57220df8e0703594a8b383381c0d24ca48e1ee07033ca2ce070330a3ae070324a46e07031ca52e070310a5ee070308a68e070300a72e0702f8a7ce0702f0a84e0702e8a8ce0702e0a94e0702dca9ce0702d8aa4e0702d4aace0702d0ab2e0702ccab8e0702ccabee0702ccac4e0702ccacae0702ccad0e0702d0ad4e0702d0ad8e0702d4adce0702dcae0e0702e0ae4e0702e8ae8e0702f0aeae0702f4aece0702fcaeee070304af0e07030caf2e070314af4e07031caf4e070324af6e070330af6e070338af6e070340af6e07034caf6e070354af4e07035caf4e070368af2e070374af0e01bbb8c6ece81babb86e6f41b93e86e10270370add0a74381c0d13b5c41d6e070330ed31677b81c0c83b346de4e070314ec7217a381c0c33afc99eee070300eb72c7d381c0bf3abcc9fae0702f4ea13a7fb81c0bb381381c0ba282381c0b8283b81c0b7284b81c0b5286381c0b4287381c0b2288381c0b1289381c0b028a381c0ae28ab81c0ad28bb81c0ab28cb81c0a928db81c0a728eb81c0a528fb81c0a2290b81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12612 :=
  Segment.checked (readColumns 128 0x242e070278a42e070278a42e070278a42e070278a42e070278a42e0702790c77390381c09e479bce40e0702752c6938fb81c0a351a5128844219563ee070285426138f381c0c06027d3e5d48e381c0bf5fab95c9d4e969636e0702f97cad56a91489b4d959a32e0702b54e5438bb81c0b353944e2ae0702dd504e389b81c0bc54930e20e0703015649386b81c0c45691ce12e0703215e45382b81c0cd5910ce00e0703456a4237db81c0d55c900de6e0703657a3f374381c0de620f4d9a3c16a8ec5ba3b171381c03a273381c03a275381c039276b81c039278b81c03927a381c03927bb81c03927db81c03927f381c03a280b81c03a282381c03b283381c03c284b81c03d286381c03e287381c03f288b81c041289b81c04228ab81c04428c381c04628d381c04828e381c04a28f381c04c28fb81c04e290381c051290b81c054290381c05728fb81c05a28eb81c05d28db81c06028c381c06428ab81c068289381c06c287b81c070286381c074285381c078283b81c07d282381c082280b81c08727fb81c08c27e381c09127d381c09727c381c09d27b381c0a3279b81c0aa278b81c0b1277381c0ba275b81c0c3273381c0d0200008d43c6350b18d41c6330518c40c62b0318940c61b061000000000000000000000000000000000000703645c4e0703649c4e0703709dee41) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨248,252,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13625 :=
  Segment.checked (readColumns 128 0x1e0e07036c9dce07035c9dce07034c9dce0703409dee0703349e0e0703289e2e07031c9e2e0703109e4e0703089e6e0702fc9e6e0702f09e8e0702e89e8e0702dc9eae0702d49eae0702c89eae0702c09eae0702b49eae0702ac9eae0702a49eae0702989eae0702909eae0702889e8e0702809e8e0702789e6e0702709e6e0702689e4e0702609e2e07025c9e0e0702549dee0702509dce07024c9dae0702449d8e0702409d4e07023c9d2e0702389cee0702349cce0702309c8e07022c9c6e07022c9c08a16fa245b88916d2205ae8816a2205a288166a205928816222057c8815c2205e8e07035d5e8b380b81c0d152a38e14e070338a24e07032ca34e070324a40e070318a4ce070310a58e070308a62e070304a6ce0702fca76e0702f8a80e0702f4a88e0702f0a90e0702eca98e0702e8aa0e0702e8aa8e0702e8aaee0702e8ab4e0702e8abce0702e8ac2e0702e8ac8e0702ecacce0702f0ad2e0702f0ad6e0702f4adce0702f8ae0e070300ae2e070304ae6e07030cae8e070310aece070318aeee07031caf0e070324af2e07032caf2e070330af4e070338af4e070340af4e070348af4e07034caf4e070354af4e07035caf4e070364af2e07036caf2e070374af0e01bbb8c6ece71ba3b06e6f11b8bd86e0fc1b6c19cce070358ed70e75b81c0cf3b4455dee070328ecb1c78b81c0c73b1489e8e070314ebd297bb81c0c33accc1f4e070304ea5387e381c0bf37fb81c0bd281381c0bb282b81c0ba283b81c0b8285381c0b6286381c0b5287381c0b3288381c0b2289381c0b028a381c0af28b381c0ad28c381c0ab28cb81c0aa28db81c0a828eb81c0a528fb81c0a3291381c0a0292b81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12737 :=
  Segment.checked (readColumns 128 0x91b81c09b291b81c09b291b81c09b291b81c09b291381c09b291381c09b459bce44e0702692469390b81c0a25124d268341991640e07028140804018123ee0702793c5c38f381c0bf5fa753a5948eb81c0be5f2b55a9b4d959638e0702f57aac5628d469a4d14da34e0702b14e5038c381c0b153934e2ce0702d9504b38a381c0bb55120e22e0702fd5646387381c0c357110e14e07031d6042383381c0cb59900e02e07033d6c3e37e381c0d35d8f4de8e070361803c374b81c0dd640e8da43916d0e05c038172381c037274381c037275b81c036277b81c036279381c03627ab81c03627c381c03627db81c03727f381c037280b81c038282381c039283b81c03a284b81c03b286381c03c287381c03d288b81c03e289b81c04028ab81c04228bb81c04428d381c04628e381c04828eb81c04a28fb81c04d28f381c04f28eb81c05228e381c05528d381c05828c381c05c28ab81c05f289b81c063288381c067287381c06b285b81c06f284b81c073283b81c078282381c07d281381c081280381c08727f381c08c27e381c09127d381c09727cb81c09d27bb81c0a427ab81c0aa279b81c0b2278b81c0ba277381c0c3274381c0d02000000000000000000000000000000000000000000000007035c5c4e07035c9c6e0703609c6e07036c9e0e21) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨252,256,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13661 :=
  Segment.checked (readColumns 128 0x77b81c0dd276381c0d8275b81c0d5276381c0d1276b81c0ce277381c0cb277b81c0c8278381c0c5278b81c0c3278b81c0c0279381c0bd279b81c0bb279b81c0b827a381c0b527a381c0b327a381c0b027a381c0ae27a381c0ac27a381c0a927a381c0a727a381c0a527a381c0a327a381c0a1279b81c09e279b81c09c279381c09b279381c099278b81c097278381c096277b81c094277381c093276b81c092276381c090275381c08f274b81c08e274381c08d273381c08c272b81c08b271b81c08a2702285be8916ea205b68816c2205aa8716921c59e87165a1c58c8716021c57488176b81c0da59a24df8e07034d528b383b81c0cf4fa44e1ee070330a2ee070324a3ce07031ca48e070314a54e07030ca5ee070304a6ae0702fca72e0702f8a7ce0702f4a86e0702f0a8ee0702eca96e0702e8a9ee0702e4aa6e0702e4aace0702e4ab2e0702e4abae0702e4ac0e0702e8ac6e0702e8acce0702ecad0e0702ecad6e0702f0adae0702f4adee0702f8ae2e070300ae6e070304ae8e07030caece070310aeee070318af0e070320af2e070324af4e07032caf4e070334af6e070338af6e070340af6e070348af6e070350af6e070358af6e070360af4e070368af4e070370af2e070378af0e01bbb906ece91babb86e6f31b93e46e10171381c0db3b6c29d2e070344ed71176b81c0cc3b4461e0e070320ecb1e79b81c0c63b0c95ece07030cebb2b7c381c0c13ac4c9f6e0702fcea33a7f381c0be380381c0bc281b81c0ba283381c0b9284381c0b7285b81c0b5286b81c0b4287b81c0b2288b81c0b1289b81c0af28ab81c0ae28b381c0ac28c381c0aa28d381c0a828e381c0a628f381c0a4290381c0a1291381c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12552 :=
  Segment.checked (readColumns 128 0x91381c09d291381c09d291381c09e291381c09e291381c09e291381c09f290b81c0a0439bce42e0702851a69390381c0a249190e3ee07028d2e6038fb81c0a54d170e3ae0702a13a5838e381c0ab4f954e34e0702bd425238cb81c0b25193ce2ee0702d94a4d38a381c0ba53928e24e0702f95248387b81c0c255918e18e0703195c44384381c0ca58908e06e070339684037f381c0d25c0f8df0e0703597a3d377b81c0da620f0d9c3a16b8e45bc39171381c038273381c037274b81c037276b81c037278381c037279b81c03727b381c03727d381c03727eb81c03827fb81c038281381c039282b81c03a284381c03b285381c03c286b81c03d287b81c03e288b81c04028a381c04128b381c04328c381c04528d381c04728e381c04928f381c04c28fb81c04e28f381c05128eb81c05428db81c05728cb81c05a28bb81c05e28a381c061289381c065287b81c069286b81c06d285381c071284381c076283381c07b281b81c07f280b81c08427fb81c08a27eb81c08f27db81c09527cb81c09b27c381c0a127b381c0a727a381c0af279381c0b6277b81c0bf275b81c0ca2000000000000000000000000000000000000000000000000703645c6e0703649c6e07036c9dce41) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨248,256,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 14109 :=
  Segment.checked (readColumns 128 0x1c0de171b81c0db272381c0d8273381c0d5273b81c0d2274b81c0cf275381c0cc275b81c0c9276381c0c6276b81c0c4277b81c0c1278381c0be278b81c0bb278b81c0b9279381c0b6279b81c0b327a381c0b127a381c0ae27ab81c0ac27ab81c0a927b381c0a727b381c0a427b381c0a227b381c0a027b381c09e27b381c09b27ab81c09927ab81c09827a381c09627a381c094279b81c093279381c091278b81c090278381c08e277381c08d276b81c08c276381c08a275381c089274381c088273b81c087272b81c086271b81c0852702145bc8416da105b08316a20c59e82164a085848215e2085d8e070375688337d381c0d756210e0ae07034d4c86386b81c0d04fa20e2ae070335328c38e381c0c9291381c0c6294381c0c3296b81c0bf299381c0bc29bb81c0b929e381c0b72a0381c0b42a2381c0b12a4381c0af2a6381c0ad2a8381c0ac2a9b81c0ab2ab381c0aa2ad381c0aa2aeb81c0aa2b0381c0aa2b1381c0aa2b2b81c0aa2b3b81c0ab2b5381c0ac2b6381c0ae2b7381c0b02b7b81c0b22b8b81c0b42b9381c0b62ba381c0b82bab81c0ba2bb381c0bd2bbb81c0bf2bc381c0c12bc381c0c42bcb81c0c62bcb81c0c92bcb81c0cb2bcb81c0ce2bcb81c0d12bcb81c0d32bc381c0d62bc381c0d92bbb81c0dc2bb3806eae31ba3a06e6ef1b8bd86e0fe70370add0573381c0d13b642dd4e07032ced31176b81c0c73b3c59e0e070310ec91a79381c0c13b0c7deae0702fcebd237bb81c0bd3ad4a1f4e0702f0ead2e7e381c0bb3a84d1fce0702e4e8d3e80b81c0b8381b81c0b7282b81c0b6283b81c0b5284b81c0b4286381c0b3287381c0b1287b81c0b0288b81c0af289b81c0ae28a381c0ad28ab81c0ab28bb81c0aa28c381c0a828d381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13339 :=
  Segment.checked (readColumns 128 0x8cb81c0a628cb81c0a728cb81c0a728cb81c0a828cb81c0a828cb81c0a928cb81c0aa28cb81c0ab449d8e32e0702b1206f38c381c0ad4a9a8e30e0702bd326638bb81c0b14e188e2ce0702cd405f38ab81c0b651170e26e0702e54a59388b81c0bc53958e1ee0702fd5253386b81c0c355944e14e07031d5c4f383b81c0ca58134e06e070339664b37fb81c0d25b124df2e0703597447379381c0da5f918dd0e0703798a4436710c5ac4216f1045c6e0701009cce0701009d4e0700fc9dae0700fc9e2e0700fc9e8e0700fc9eee0700fc9f4e0700fc9fae070100a00e070100a06e070104a0ce070104a12e070108a18e07010ca1ce070110a22e070118a26e07011ca2ce070124a30e070128a34e070130a3ae070138a3ee070140a42e07014ca44e070154a46e070160a48e070168a48e070174a48e070180a48e070190a46e07019ca40e0701a8a3ae0701b8a32e0701c8a2ae0701d8a22e0701eca1ae0701fca12e070210a0ae070224a04e0702389fee07024c9f6e0702649f0e0702789ece0702949e6e0702ac9e0e0702cc9dae0702eca5f1f75381c0c4399c55cae070344e690b19a41866700199bec664f7198bcc660f0197bb465ceb1963a8656e8194b9c650e6193394648e5191390640e418f390638e418d39062ee418ab94624e6187b9c618e8184ba460aec17fbbc40000000000000000000001c0de10) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨248,256,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13917 :=
  Segment.checked (readColumns 128 0x71381c0db272381c0d8272b81c0d5273381c0d2274381c0cf274b81c0cc275381c0ca275b81c0c7276381c0c4276b81c0c2277381c0bf277381c0bc277b81c0ba278381c0b7278b81c0b5278b81c0b2279381c0b0279381c0ad279381c0ab279b81c0a8279b81c0a6279b81c0a4279b81c0a1279b81c09f279b81c09d279381c09b279381c099278b81c098278381c096277b81c095277381c093276b81c092276381c090275b81c08f275381c08e274381c08d273b81c08b272b81c08a272381c089271381c0892702205bc8716da1c5b08616a2185a085165a1458a8515fa1457285176381c0dd58218df6e07035d5088382b81c0d35022ce1ce07033d2a9238b381c0cc28e381c0c9291b81c0c6294b81c0c3297381c0c0299b81c0be29c381c0bb29eb81c0b82a0b81c0b62a3381c0b42a5381c0b22a7381c0b02a8b81c0af2aab81c0ae2ac381c0ad2adb81c0ad2af381c0ac2b0b81c0ac2b2381c0ac2b3b81c0ad2b4b81c0ad2b6381c0ae2b7381c0b02b8381c0b22b8b81c0b42b9b81c0b62bab81c0b72bb381c0ba2bbb81c0bc2bc381c0be2bcb81c0c02bd381c0c22bd381c0c52bdb81c0c72bdb81c0ca2bdb81c0cc2bdb81c0cf2bdb81c0d12bdb81c0d42bd381c0d72bd381c0da2bcb81c0dc2bc3806eee41bb3a46eaf01ba3dc6e4ff70370ae10673b81c0d13b7435d4e07032ced91276b81c0c73b4c5de0e07030cecd1c79b81c0c13b1c81ece0702fcec1257c381c0bd3ae4a9f6e0702eceb12f7eb81c0ba3a9cd600e0702e0e933f81381c0b7382381c0b6283b81c0b5284b81c0b4285b81c0b2286b81c0b1287b81c0b0288b81c0af289b81c0ad28a381c0ac28b381c0ab28bb81c0aa28cb81c0a828d381c0a728db81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13029 :=
  Segment.checked (readColumns 128 0x236e070294a36e070294a36e070298a34e070298a34e07029ca34e0702a0a34e0702a4a34e0702a90a7538cb81c0ac461b8e32e0702b5226938c381c0af4a990e2ee0702c5326038b381c0b34e174e2ae0702d93e5a389b81c0b95115ce24e0702f14854388381c0bf53944e1ae07030d524f385381c0c756134e0ee0703295c4b381b81c0ce58924dfee0703496a4737cb81c0d55c914de6e0703657c44374381c0de62108d9a4116a9005ba3f171381c03e273381c03e274b81c03d276b81c03d278381c03d279b81c03d27b381c03d27cb81c03d27e381c03d27fb81c03e281381c03f282b81c03f284381c040285b81c041286b81c042288381c044289381c04528a381c04728bb81c04828cb81c04a28db81c04c28eb81c04e28fb81c051290381c053290381c056290b81c059290b81c05c290b81c05f290381c06228fb81c06528e381c06928cb81c06d28ab81c071289381c075287381c079285b81c07e283b81c082282381c087280b81c08c27f381c09227db81c09727c381c09d27b381c0a4279b81c0aa278381c0b2277381c0ba275381c0c429646dcae070344e611019842c65f0519740065cfc196be0658f5195bc8654f0194bbc64eed1933b0648eb1913ac640ea18f3a8638ea18d3a8630ea18aba8626eb1883b061aed1853b860cf0180bcc4000000000000000000000001c0de10) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨248,256,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13893 :=
  Segment.checked (readColumns 128 0x6fb605c0d4171381c0d1271b81c0ce272381c0cb272b81c0c8273381c0c6273b81c0c3274381c0c0274b81c0bd275381c0bb275b81c0b8275b81c0b5276381c0b3276b81c0b0276b81c0ad277381c0ab277381c0a8277b81c0a6277b81c0a3277b81c0a1277b81c09f277b81c09d277381c09b277381c09a276b81c098276b81c096276381c094275b81c093275381c091274b81c090274381c08f273b81c08d272b81c08c272381c08b271381c08a2702245be8816e21c5b28716b2185a486166a1458e85160a1057684176381c0dd59a14df4e07035d5686382381c0d452224e1ae070341388c38a381c0cd28db81c0ca290b81c0c6293b81c0c3296b81c0bf299381c0bb29bb81c0b829e381c0b42a0381c0b12a2b81c0ae2a4b81c0ac2a6b81c0a92a8381c0a82aa381c0a62abb81c0a62ad381c0a52af381c0a52b0381c0a52b1b81c0a52b3381c0a62b4381c0a72b5b81c0a82b6b81c0a92b7b81c0ab2b8b81c0ae2b9381c0b02ba381c0b22bab81c0b42bbb81c0b62bc381c0b92bcb81c0bb2bd381c0be2bd381c0c02bdb81c0c32bdb81c0c62bdb81c0c82bdb81c0cb2bdb81c0ce2bdb81c0d12bdb81c0d42bdb81c0d72bd381c0da2bcb81c0dd2bcb806f0e61bb3b46eaf41ba3f1c0dc2b9411cce070340ee10974b81c0ca3b7439dae070314ed91378381c0c23b4c5de4e0702fcecf1b7ab81c0bc3b247df0e0702e8ec3237d381c0b93aec9dfae0702dceb32c7fb81c0b63aacc602e0702d4e9f3781b81c0b4382b81c0b3283b81c0b2284b81c0b2285b81c0b1286b81c0b0287381c0af288381c0ae289381c0ad28a381c0ac28ab81c0ab28b381c0aa28bb81c0a928c381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13609 :=
  Segment.checked (readColumns 128 0x8c381c0a828bb81c0a928b381c0aa28ab81c0ac28ab81c0ad28ab81c0ae28a381c0af28a381c0b028a381c0b2289b81c0b3431d4e26e0702d51a6e389381c0b7491a4e22e0702e52c65388381c0bb4d184e1ee0702f93c5e387381c0c05096ce18e07030d4858385381c0c653954e0ee0703255453382b81c0cc56940e02e07033d624e37eb81c0d25a130df0e070359724a379381c0da5f124dd0e07037988473669185aa4516e9105c4e07010c9cae0701089d0e0701089d8e0701049dee0701049e4e0701049eae0701049f0e0701049f6e0701049fce070108a02e070108a08e07010ca0ce070110a12e070114a18e070118a1ce07011ca20e070120a26e070128a2ae07012ca2ee070134a32e07013ca36e070144a3ae07014ca3ee070158a40e070160a40e07016ca42e070178a42e070184a42e070190a40e07019ca3ee0701aca3ce0701b8a38e0701c8a32e0701d8a28e0701e8a20e0701f8a16e07020ca0ee070220a08e070234a00e0702489fae0702609f2e0702789ece0702909e6e0702ac9e0e0702c8a652276b81c0ba39b469d4e070310e711172b81c0d139cc246730319c3f4670f719bbcc66cef19b3b066ae919a398666e4198b8c660e1197b8065ae0196381c0de295381c0dd294b81c0dc293b81c0dc292b81c0db291b81c0db290b81c0db28fb81c0db28eb81c0db28db81c0db28cb81c0db28bb81c0db28a381c0dc288b81c0dc287b81c0dd286381c0de284b8060ce01813845fee317db945eee810000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨248,256,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13689 :=
  Segment.checked (readColumns 128 0x6fb585c0d217033c5c4e0703349c6e0703289c8e07031c9cae0703109cce0703049cce0702fc9cee0702f09d0e0702e49d2e0702dc9d2e0702d09d4e0702c89d4e0702bc9d6e0702b49d6e0702a89d6e0702a09d8e0702949d8e07028c9d8e0702849d6e07027c9d6e0702749d4e0702709d4e0702689d2e0702609d2e07025c9d0e0702549cee0702509cce0702489cae0702449c6e0702409c4e07023c9c08d16fa305ba8b16da2c5b08a16aa245a48916722059288161a2057a8815ba1c5d8e0703755e8937db81c0d75322ce0ae07034d3a8f387381c0d028ab81c0cd28e381c0ca291b81c0c6294b81c0c3297381c0c029a381c0bd29cb81c0b929eb81c0b62a1381c0b42a3381c0b12a5381c0af2a7381c0ad2a9381c0ab2aab81c0aa2acb81c0a92ae381c0a82afb81c0a82b1381c0a82b2b81c0a82b4381c0a82b5381c0a92b6b81c0aa2b7b81c0ac2b8b81c0ad2b9b81c0af2ba381c0b12bb381c0b32bbb81c0b62bcb81c0b82bd381c0ba2bdb81c0bc2be381c0bf2be381c0c12beb81c0c42beb81c0c72bf381c0c92bf381c0cc2bf381c0cf2bf381c0d22beb81c0d52beb81c0d72be381c0da2be381c0de2bdb846f4e71bcbb86eef51bb3f5c0dc2ba415cce070340ee50b75381c0ca3b8441dae070314edd1478381c0c13b6465e6e0702f8ed31d7b381c0bc3b3485f2e0702e8ec7257db81c0b83afca5fce0702d8eb92e80381c0b53abcce04e0702d0ea33982381c0b3383b81c0b2284b81c0b1285b81c0b0286381c0af287381c0af288381c0ae289381c0ad28a381c0ab28ab81c0aa28bb81c0a928c381c0a828cb81c0a728d381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13342 :=
  Segment.checked (readColumns 128 0x8cb81c0a628c381c0a828c381c0a928bb81c0aa28b381c0ab28b381c0ac28ab81c0ae28ab81c0af28ab81c0b128a381c0b2419cce26e0702d1166c389b81c0b64819ce24e0702e12863388b81c0bb4c17ce20e0702f5365c387381c0c04f964e18e0703094456385381c0c55294ce10e0703215051382b81c0cb56138e02e07033d5e4c37eb81c0d259928df0e0703596e48379381c0d95e91cdd0e07037986453661105a84316d9085c041172381c040274381c040275b81c03f277381c03f278b81c03f27a381c03f27bb81c03f27d381c03f27eb81c040280381c040281b81c041282b81c041284381c042285381c044286b81c045287b81c046288b81c048289b81c04928ab81c04b28bb81c04d28cb81c04f28db81c05128e381c05428eb81c05628eb81c05928eb81c05c28eb81c05f28eb81c06228e381c06528db81c06928d381c06d28c381c07028ab81c074288b81c079286b81c07d284b81c082283381c087281381c08c27fb81c09127e381c09727cb81c09d27b381c0a327a381c0aa278b81c0b1277381c0ba297c85d4e07030ce671672b81c0d039ac3466b0719ac04668fc19a3dc666f31993c0664ed198bac660e9197b9c65ae5196390654e3194b8864ee1193380648e0191380642e018fb8063ae070378a36e070378a32e070378a2ce018a380622e0187b80618e1184b8860ce31813945fee617dba45eaec100000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨248,256,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13754 :=
  Segment.checked (readColumns 128 0x71381c0db271b81c0d8272b81c0d5273381c0d2273b81c0d0274381c0cd274b81c0ca274b81c0c8275381c0c5275b81c0c2276381c0c0276381c0bd276b81c0bb277381c0b8277381c0b6277b81c0b3277b81c0b1277b81c0ae278381c0ac278381c0aa278381c0a7278381c0a5278381c0a3278381c0a1278381c09f277b81c09d277381c09b277381c09a276b81c098276381c097275b81c095275381c094274b81c092274381c091273381c090272b81c08f272381c08e271381c08d2702305bc8b16e2285b48a16ba245a88916822459888163a205828815da2056a89176381c0dc56228df6e070359468d383381c0d2287b81c0cf28b381c0cc28eb81c0c9292381c0c6295381c0c3297b81c0c129ab81c0be29d381c0bc29f381c0ba2a1b81c0b82a3b81c0b62a5b81c0b42a7b81c0b32a9b81c0b12ab381c0b02ad381c0b02aeb81c0af2b0381c0af2b1b81c0af2b3381c0af2b4b81c0af2b5b81c0b02b7381c0b02b8381c0b22b9381c0b42b9b81c0b52bab81c0b72bbb81c0b92bc381c0bb2bcb81c0bd2bd381c0bf2bdb81c0c12be381c0c32be381c0c62beb81c0c82beb81c0cb2beb81c0cd2beb81c0d02beb81c0d22beb81c0d52beb81c0d72be381c0da2bdb81c0dd2bdb806f4e51bcbac6eef11bb3e06e90070370ae50773b81c0d13b8439d6e07032cedd1377381c0c63b5c61e2e07030ced31d7a381c0c03b3489eee0702f8ec5277cb81c0bc3afcadf8e0702e8eb5317f381c0b93aacde02e0702dce994081b81c0b6383381c0b5284381c0b4285381c0b2286381c0b1287b81c0b0288b81c0ae289b81c0ad28a381c0ac28b381c0aa28c381c0a928cb81c0a828d381c0a728e381c0a528eb81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12701 :=
  Segment.checked (readColumns 128 0x238e07028ca38e070290a38e070290a38e070294a36e070298a36e07029ca36e0702a0a36e0702a9007538d381c0ab449b0e32e0702b51c6738cb81c0af4918ce30e0702c52c5f38bb81c0b34c96ce2ae0702d9385838a381c0b94f954e24e0702f14452388381c0bf5213ce1ae07030d4e4d385b81c0c65512ce0ee0703295a49382381c0ce5811cdfee070345664537d381c0d55c10cde6e0703657a41374381c0de61900d983f16a0f85b83d1700f05cae0700f09d0e0700ec9d8e0700ec9dee0700ec9e4e0700ec9ece0700ec9f2e0700ec9f8e0700ec9fce0700f0a02e0700f0a08e0700f4a0ee0700f8a12e0700fca18e070100a1ce070108a22e07010ca26e070114a2ae070118a2ee070120a32e070128a36e070134a38e07013ca3ae070144a3ce070150a3ce07015ca3ce070168a3ce070174a3ae070180a36e070190a30e07019ca2ae0701aca24e0701bca1ee0701cca18e0701e0a12e0701f0a0ce070204a06e070218a00e07022c9fce0702449f6e0702589f2e0702709ece07028c9e8e0702a49e2e0702c49dce0702e49d6e07030c9cce070340a5118194c446530c194c1c653021943f864efb193be064cf61923d0646f3190bc863ef218f3c4638f118cbc062ef118abc4624f1187bc8618f3184bd4608f8100000000000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨248,256,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13476 :=
  Segment.checked (readColumns 128 0x1bcd416fb445c0ce17032c5c4e0703249c6e0703189c6e07030c9c8e0703009cae0702f89cae0702ec9cce0702e49cce0702d89cee0702d09cee0702c49d0e0702bc9d0e0702b09d0e0702a89d0e0702a09d0e0702949d0e07028c9d0e0702889cee0702809cee0702789cce0702709cce07026c9cae0702649c8e0702609c6e0702589c4e0702549c09417024c5bc9116ea405b68f16ca385ae8e16a2345a28c1672305928c162a3057e8b15ca2c5668b176381c0dc55234df6e0703593e92383381c0d2287381c0cf28b381c0cc28eb81c0c9292381c0c6295381c0c4297b81c0c129ab81c0be29d381c0bb29fb81c0b82a1b81c0b62a4381c0b42a6381c0b22a8381c0b02aa381c0ae2abb81c0ad2adb81c0ac2af381c0ab2b0b81c0ab2b2381c0ab2b3b81c0ab2b5381c0ab2b6381c0ab2b7b81c0ac2b8b81c0ae2b9b81c0af2bab81c0b12bb381c0b32bc381c0b52bd381c0b72bdb81c0b92be381c0bb2beb81c0be2bf381c0c02bf381c0c22bfb81c0c52bfb81c0c72c0381c0ca2c0381c0cd2c0381c0d02c0381c0d22bfb81c0d52bfb81c0d82bf381c0db2bf381c0de2beb886f8e81bdbbc6f4f61bc3f9c0dc2bb419cee070340ee90c75381c0c93b9445dce070314ee11678b81c0c13b7469e8e0702f8ed71e7bb81c0bb3b4489f2e0702e4ecb277e381c0b73b14adfee0702d8ebd3080b81c0b43accd606e0702ccea73b83381c0b2384381c0b1285381c0b0286381c0af287381c0ae288381c0ad289381c0ac28a381c0ab28ab81c0aa28bb81c0a928c381c0a728d381c0a628db81c0a528e381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13072 :=
  Segment.checked (readColumns 128 0x8db81c0a528d381c0a628cb81c0a728cb81c0a828c381c0aa28bb81c0ab28bb81c0ac28b381c0ae28b381c0af28ab81c0b1409c8e28e0702cd106a389b81c0b546994e24e0702dd2461388b81c0ba4a974e20e0702f1325a387b81c0bf4e958e1ae0703094054385b81c0c551944e10e0703214c4e382b81c0cb55130e04e0703395c4a37f381c0d259120df2e0703556c46379381c0d95e110dd0e07037984433659085a64016d1005c03f172381c03e273b81c03d275381c03d276b81c03d278381c03d279b81c03d27b381c03d27cb81c03d27e381c03d27fb81c03e280b81c03f282381c03f283b81c040284b81c041285b81c043287381c044288381c046289381c04728a381c04928b381c04b28bb81c04d28cb81c04f28d381c05228d381c05528db81c05728db81c05a28d381c05d28d381c06028cb81c06428c381c06728b381c06b28a381c06f288b81c073287381c077285b81c07c284381c080282b81c085281381c08b27fb81c09027e381c09627cb81c09c27bb81c0a227a381c0a9278b81c0b0277381c0b9275b81c0c3296475cce070340e6112198c3066106198404660fc197be065ef51973c865aef1963b4656ec1953a8652e9193ba064ce7192398646e5190b9063ee418eb90636e318cb8c62ee318ab8c626e3188b9061ce4185b94610e6182ba0602e917ebac5f0ef10000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨248,252,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 14307 :=
  Segment.checked (readColumns 128 0x1cce0703709cce0703649cee0703589d0e07034c9d2e0703409d4e0703349d6e07032c9d6e0703209d8e0703149dae07030c9dae0703009dce0702f89dce0702ec9dee0702e49dee0702dc9dee0702d09dee0702c89e0e0702c09e0e0702b49e0e0702ac9e0e0702a49e0e07029c9dee0702949dee07028c9dee0702849dce07027c9dce0702749dae07026c9d8e0702689d6e0702609d4e07025c9d2e0702549d0e0702509cee07024c9cce0702489cae0702449c6e0702409c4e07023c9c08e16f2345b88c16d22c5b08b16b2285a68a168228598891642245868915ea2456e8917a381c0d75722ce02e0703454c8d385381c0ce4e248e26e070328a34e07031ca42e070310a4ee070308a5ae0702fca66e0702f4a70e0702eca7ae0702e0a84e0702d8a8ce0702d4a94e0702cca9ce0702c4aa4e0702c0aace0702bcab4e0702bcabae0702b8ac0e0702b8ac6e0702b8acce0702b8ad2e0702b8ad8e0702bcadce0702bcae0e0702c0ae4e0702c8ae8e0702ccaece0702d4af0e0702dcaf2e0702e0af6e0702e8af8e0702f0afae0702f8afce070304afce07030cafee070314b00e07031cb00e070328b00e070330b00e07033cb00e070348b00e070350afee07035cafee070368afce070374afae01be3946f6ea1bd3c06f0f61bbbfdcce070354eeb0775b81c0cc3b9c35dee07031cee11279381c0c23b745deae0702fced71c7c381c0bc3b4c85f6e0702e8ecb257eb81c0b83b14aa00e0702dcebd2f81b81c0b53accd60ae0702d0ea73c83b81c0b2385381c0b1286381c0b0287381c0af288381c0ad289b81c0ac28ab81c0ab28b381c0aa28c381c0a828cb81c0a728db81c0a628e381c0a528eb81c0a428fb81c0a2290381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13233 :=
  Segment.checked (readColumns 128 0x8fb81c0a028fb81c0a028fb81c0a128fb81c0a128fb81c0a128fb81c0a228fb81c0a3429c0e3ce070291186a38f381c0a548994e3ae0702992c6038e381c0a84d174e38e0702a93a5938d381c0ad50158e32e0702c1465338bb81c0b352940e2ae0702dd4e4d389b81c0bb5492ce20e0702fd5649386b81c0c35711ce14e07031d6044383381c0cb5990ce02e07033d6e4137e381c0d35d8fcde8e07035d803e374b81c0dd640f4da23b16c8e85be3a171b81c039273b81c038275b81c038277381c038278b81c03827ab81c03827c381c03827db81c03827f381c038280b81c039282381c03a283381c03a284b81c03b286381c03d287381c03e288381c03f289381c04128a381c04228b381c04428c381c04628d381c04828e381c04a28eb81c04d28f381c04f28fb81c05228fb81c05528fb81c05828fb81c05b28fb81c05e28e381c06228d381c06528bb81c06928a381c06d288b81c072287381c076285b81c07a284381c07f283381c084281b81c08a280b81c08f27f381c09527e381c09b27cb81c0a127bb81c0a827a381c0b0279381c0b8277381c0c2274381c0d02954486530d194c206510419440464efe1933ec64afa1923e0644f7190bd863ef518ebd4636f518cbd062ef518a3d4624f5187bd8618f8183be840000000000000000000000000001c0db1703705d0e21) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨252,256,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 14328 :=
  Segment.checked (readColumns 128 0x1c4e0703749c8e0703689cce07035c9cee0703509d0e0703449d2e0703389d2e0703309d4e0703249d6e0703189d8e0703109d8e0703049dae0702fc9dae0702f09dce0702e89dce0702dc9dce0702d49dee0702cc9dee0702c09dee0702b89dee0702b09dee0702a89dee0702a09dee0702949dee07028c9dce0702849dce07027c9dae0702789dae0702709d8e0702689d6e0702649d4e07025c9d2e0702589d0e0702509cee07024c9cce0702489cae0702449c6e0702409c4e07023c9c08e16fa345ba8c16da2c5b28b16b2285a88a168a2459a89164a2458a8915fa2457489176b81c0da59228df8e07034d528c383b81c0cf5023ce20e070330a2ee070324a3ee070318a4ae07030ca56e070300a62e0702f8a6ce0702eca76e0702e4a80e0702dca8ae0702d4a92e0702cca9ae0702c8aa2e0702c0aaae0702bcab0e0702b8ab8e0702b8abee0702b4ac4e0702b4acae0702b4ad0e0702b4ad6e0702b8adae0702b8ae0e0702bcae4e0702c0ae8e0702c8aece0702ccaf0e0702d4af2e0702dcaf6e0702e4af8e0702ecafae0702f4afce0702fcafee070304afee07030cb00e070318b00e070320b02e07032cb02e070334b02e070340b02e07034cb00e070354b00e070360afee07036cafce070378afae21be39c6f6ed1bd3cc6f0fb71381c0db3bbc0dd2e07033ceeb0a76b81c0c93b9c3de0e070310ee1147a381c0c03b7465ece0702f4ed71e7cb81c0bb3b4489f8e0702e4ecb277fb81c0b73b0cae02e0702d4ebb3082381c0b43accda0ce0702ccea53d84b81c0b2385b81c0b0286b81c0af287b81c0ae289381c0ad28a381c0ab28ab81c0aa28bb81c0a928cb81c0a828d381c0a728db81c0a528e381c0a428f381c0a328fb81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13186 :=
  Segment.checked (readColumns 128 0x23ee070284a3ee070284a3ee070288a3ee070288a3ee07028ca3ee07028ca3ce070290a3ce070295087038f381c0a6459a4e3ae0702a1206438eb81c0a94a180e38e0702ad305c38db81c0ae4d964e32e0702c53c5538c381c0b450948e2ce0702dd485038a381c0ba53134e22e0702f9524b387b81c0c255920e16e0703155c46384381c0c958910e06e0703356a4237f381c0d15c904df0e0703557c3f377b81c0da620f8d9a3d16b0f05ba3b1700e85cae0700e49d2e0700e49d8e0700e49e0e0700e09e6e0700e09ece0700e09f2e0700e09f8e0700e49fee0700e4a04e0700e8a0ae0700eca0ee0700eca14e0700f4a18e0700f8a1ee0700fca22e070100a26e070108a2ae070110a2ee070118a32e070120a34e070128a38e070130a3ae07013ca3ce070144a3ce070150a3ee07015ca3ee070168a3ce070174a3ce070180a36e070190a30e0701a0a2ae0701b0a26e0701c0a20e0701d0a1ae0701e4a14e0701f4a0ee070208a08e07021ca04e0702349fee0702489fae0702609f4e07027c9f0e0702949eae0702b49e6e0702d49e0e0702f89d6e070328a531419543865309194c14651011943f864efb1933e464af8191bd8644f51903d063cf418ebcc636f318cbcc62cf318a3d0622f41873d4616f6183be440000000000000000000000000001c0dd10) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨248,256,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 13241 :=
  Segment.checked (readColumns 128 0x6e3505bad016fb345c0cb1703205c0c51703085c4e0703009c4e0702f49c6e0702ec9c6e0702e09c8e0702d89c8e0702cc9c8e0702c49c8e0702bc9cae0702b09cae0702a89cae0702a09c8e0702989c8e0702909c8e0702889c6e0702849c6e07027c9c4e0702789c09c17026c5be9916f2605ba9716da585b49416c24c5ac9216a2485a491167a4059890164a405889015fa405749015a24055c90176381c0dc51a54df8e070358a0ce070348a1ee07033ca2ee070330a3ce070324a4ae070318a56e070310a62e070304a6ce0702f8a76e0702f0a80e0702e4a8ae0702dca92e0702d4a9ae0702d0aa2e0702c8aaae0702c4ab2e0702bcab8e0702b8ac0e0702b8ac6e0702b4acce0702b4ad2e0702b4ad8e0702b4adce0702b4ae2e0702b8ae6e0702bcaeae0702c4aeee0702ccaf0e0702d0af4e0702d8af8e0702e0afae0702e8afce0702f0afee0702fcb00e070304b02e07030cb02e070318b04e070320b04e07032cb04e070338b04e070340b04e07034cb04e070358b02e070364b02e070370b00e01bfb8c6fce91bebc06f8f71bd3fdc0dc2bcc1dcee070340eef0d75b81c0c93bac49dce070310ee51778b81c0c03b846de8e0702f4edb207bb81c0bb3b5491f4e0702e4ecf287eb81c0b73b24b600e0702d4ec13181381c0b33adcde0ae0702c8eab3d83b81c0b1384b81c0b0285b81c0af286b81c0ae287b81c0ad288b81c0ac289b81c0ab28ab81c0a928bb81c0a828cb81c0a728d381c0a628db81c0a528eb81c0a328f381c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 12767 :=
  Segment.checked (readColumns 128 0x8eb81c0a328e381c0a428db81c0a528d381c0a728cb81c0a828cb81c0a928c381c0ab28bb81c0ad28bb81c0ae28b381c0b03f1c0e2ae0702c90c6838a381c0b44598ce26e0702dd1e5f389381c0b94996ce22e0702f12e58387b81c0be4d950e1ae0703053c52385b81c0c45093ce12e07031d4a4c383381c0ca54128e04e070339584837f381c0d158118df2e0703556a44379b81c0d95d908dd0e07037982413650fc5a43e16c8f45be3d171b81c03c273381c03b274b81c03b276b81c03b278381c03a279b81c03a27b381c03b27c381c03b27db81c03b27f381c03c280381c03c281b81c03d282b81c03e284381c03f285381c041286381c042287381c044288381c045289381c04728a381c04928ab81c04b28bb81c04e28c381c05028c381c05328c381c05528c381c05828c381c05c28bb81c05f28b381c06228ab81c066289b81c069289381c06d287b81c071286381c076284b81c07a283b81c07f282381c084280b81c08927fb81c08f27e381c09527d381c09b27bb81c0a127a381c0a8279381c0b0277b81c0b8275b81c0c2273381c0d0294c6865512195c3465707195c08656fe1953e8654f7194bd4650f3193bc464cf0192bb8646ed1913b0640eb18fbac63aea18dba8632e918bba462ae9189ba4622e9187ba461aea1853a860cec181bb45fcf010000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨248,256,192,256,81920,98304⟩ := (cutB 224 (cutF 90112 (cutB 208 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutF 94208 (cutB 208 b4_ok b5_ok) (cutA 252 b6_ok b7_ok))) (cutF 90112 (cutB 240 (cutF 86016 b8_ok b9_ok) (cutF 86016 b10_ok b11_ok)) (cutF 94208 (cutB 240 b12_ok b13_ok) (cutB 240 (cutA 252 b14_ok b15_ok) b16_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
