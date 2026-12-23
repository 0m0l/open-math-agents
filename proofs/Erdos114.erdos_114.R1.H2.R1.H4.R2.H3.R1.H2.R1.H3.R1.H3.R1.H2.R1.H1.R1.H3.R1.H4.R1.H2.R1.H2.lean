import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
def b0 : Box := ⟨176,184,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14058 :=
  Segment.checked (readColumns 128 0x89b81c0c2289b81c0bf289b81c0bc289b81c0b9289b81c0b6289b81c0b3289b81c0b1289381c0ae289381c0ab289381c0a9288b81c0a7288b81c0a4288381c0a2288381c0a0287b81c09e287381c09c286b81c09a286b81c098285b81c096285381c094284381c093283b81c092282b81c090282381c08f281381c08e280381c08d27f381c08c27e381c08b27d381c08a27bb81c08927ab81c089279381c089278381c088276b81c088275381c089273b81c089272381c0892702245ba8a16c2285a48b1652305868d15da385dce070371629137d381c0d852a5ce08e070354a16e070348a24e070340a30e070334a3ce07032ca46e070324a50e07031ca58e070314a62e070310a6ae07030ca72e070308a78e070304a80e070300a86e070300a8ce070300a92e070300a98e070300a9ee070304aa2e070304aa8e070308aace07030cab0e070310ab4e070314ab8e070318abae070320abce070328abee07032cac0e070334ac0e07033cac2e070344ac2e070348ac2e070350ac2e070358ac2e070360ac0e070368ac0e07036cabee070374abce01aeb8c6b6e71ad3b06b0f11ab3d86a6fc1a840469b081a4c386871619e4852a8f273381c0da277381c0d3279b81c0d027b381c0ce27d381c0cc27eb81c0ca280381c0c9281b81c0c7283381c0c6284b81c0c4286381c0c2287b81c0c0289b81c0be28b381c0bc28d381c0ba28f381c0b8291381c0b5293381c0b2296381c0af298b81c0ab29bb81c0a829eb81c0a42a1b81c0a02a4381c09b2a6b81c0972a9381c0952ab381c0942acb81c0932aeb81c0932b0381c0932b1b81c0932b3381c0942b4b81c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13135 :=
  Segment.checked (readColumns 128 0x254e070150a52e070148a4ee07013ca4ae070134a46e07012ca40e070120a3ce070118a36e070110a30e070249244338ab81c09148904e22e070241203f387381c08f478f8e12e0702dd6e8e470f1208e0702dd6e8e470ed1fee07033198b75ba351a3a57cb81c0d2648e4de2e07036992383723819c3726b8dc5c4e0700d89cee0700d89d8e0700d89e2e0700d89eae0700d89f2e0700d89fae0700dca02e0700dca08e0700e0a10e0700e4a16e0700e4a1ee0700e8a22e0700f0a28e0700f4a2ce0700fca30e070100a34e070108a36e070110a3ae070118a3ce070120a3ee070128a3ee070130a40e07013ca40e070144a40e070150a3ee07015ca3ae070168a36e070174a32e070184a2ce070190a26e0701a0a22e0701b0a1ce0701c0a16e0701d0a10e0701e0a0ce0701f4a06e070204a02e0702189fee07022c9f8e0702409f4e0702549f0e0702689ece0702809eae0702949e6e0702ac9e2e0702c89dee0702e09dae0703009d4e0703249c8e07035880000000000000000000000000000000001aebf16fae85c4e0702e09cae0702dc9cee0702d89d2e0702dc9d6e0702dc9dae0702e09dce0702e89dee0702ec9e0e0702f49e0e0703009e0e07030c9dce07031c9d4e07032ca08f872b81c0d1384bc9c0d82863a861ce0187381c0da287b81c0d5288381c0d1288b81c0cd289381c0c9289381c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨176,184,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14141 :=
  Segment.checked (readColumns 128 0x218e070314a1ae070308a1ae0702fca1ae0702f0a1ae0702e4a1ae0702d8a1ae0702cca1ae0702c4a1ae0702b8a1ae0702b0a1ae0702a4a1ae07029ca18e070294a18e070288a18e070280a16e070278a14e070270a14e070268a12e070260a0ee070258a0ce070254a0ae07024ca06e070248a04e070244a00e0702409fce0702389f8e0702349f6e0702309f2e07022c9ece0702289e8e0702289e4e0702249dee0702249dae0702209d4e0702209cee0702209c8e0702209c08816f2205b289169a245988a16222857a8b177381c0dc59a34df6e0703615491382381c0d5286381c0d2289381c0cf28cb81c0cc28f381c0ca292381c0c7294b81c0c5296b81c0c3299381c0c129b381c0bf29d381c0be29f381c0bd2a0b81c0bc2a2b81c0bc2a4381c0bb2a5b81c0bb2a7381c0bb2a8b81c0bb2a9b81c0bc2ab381c0bc2ac381c0bd2ad381c0be2ae381c0bf2af381c0c12afb81c0c22b0b81c0c42b1381c0c62b1b81c0c82b1b81c0ca2b2381c0cb2b2381c0cd2b2b81c0cf2b2b81c0d12b2b81c0d32b2381c0d52b2381c0d82b1b81c0da2b1b81c0dc2b1381c0de2b0b846bee51af3a46b8ee1ad3cc6b0f91aabf86a7041a7c2c697111a2c71cae070364e772a76381c0d2378381c0ce27a381c0cb27bb81c0c927d381c0c827eb81c0c6280381c0c5281b81c0c4283381c0c2284381c0c1285b81c0c0287381c0be288b81c0bd28a381c0bb28bb81c0ba28db81c0b828fb81c0b5291b81c0b3294381c0b1297381c0ae29ab81c0ab29db81c0a92a1381c0a62a4381c0a22a7381c0a02a9381c09e2ab381c09c2acb81c09b2aeb81c09a2b0381c09a2b1b81c09a2b3381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12832 :=
  Segment.checked (readColumns 128 0x92b81c057292381c054291b81c052290b81c04f290381c0974b934e3ce0702592c4b38db81c0954a924e32e070251284738b381c09349914e26e0702492443388381c09148904e18e0702412040384381c0b85c23d1e3e482381c0b85c23d1e3d47f381c0cc662dd6e8e470f15f0e07034d903b378381c0db648e8dc8e0668e49ac381700e05cce0700dc9d6e0700dc9e0e0700dc9e8e0700dc9f0e0700dc9f8e0700dca00e0700e0a06e0700e0a0ee0700e4a14e0700e8a1ae0700eca20e0700f0a26e0700f4a2ce0700f8a32e070100a36e070108a3ae07010ca3ee070114a40e07011ca42e070128a44e070130a46e070138a46e070144a48e07014ca46e070158a44e070164a40e070174a3ce070180a36e07018ca30e07019ca2ae0701aca24e0701bca1ee0701cca18e0701dca12e0701eca0ce070200a08e070210a02e0702249fce0702389f8e07024c9f4e0702649f0e0702789eae0702909e6e0702a89e2e0702c49dee0702dc9dae0702fc9d4e0703209c8e0703548000000000000000000000000000000000001a2c816e3045c0be171b81c0bd272b81c0bc273b81c0bc274381c0bd274b81c0be275381c0c0275381c0c2275381c0c5274b81c0c8273b81c0cc272381c0d127f3d9c0d82823b060ce1183b81c0db284381c0d7284b81c0d3285381c0cf285b81c0cb286381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨176,184,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13914 :=
  Segment.checked (readColumns 128 0x21ee07030ca1ee070300a1ee0702f4a1ee0702e8a1ee0702dca1ee0702d4a1ee0702c8a1ee0702c0a1ce0702b4a1ce0702aca1ce0702a0a1ae070298a1ae070290a18e070288a16e070280a14e070278a14e070270a12e070268a0ee070260a0ce07025ca0ae070254a06e070250a02e07024ca00e0702489fce0702449f8e0702409f4e07023c9f0e0702389ece0702349e8e0702309e2e0702309dee0702309d8e0702309d2e0702309cce0702309c6e0702309c08d16ea345b08e169a3c59a90162a4457c9215b2505dce070371549937db81c0d8282381c0d5286381c0d2289b81c0cf28cb81c0cd28fb81c0cb292381c0c9294b81c0c8297381c0c6299381c0c529b381c0c429d381c0c329f381c0c32a1381c0c22a2b81c0c22a4381c0c22a6381c0c22a7381c0c22a8b81c0c22aa381c0c32ab381c0c42ac381c0c52ad381c0c52ae381c0c62af381c0c82b0381c0c92b0b81c0cb2b1381c0cc2b1b81c0ce2b1b81c0d02b2381c0d12b2381c0d32b2381c0d52b2381c0d72b2381c0d82b1b81c0da2b1b81c0dc2b1381c0de2b0b806c0e41af3a46baed1adbc86b2f71ab3f46a9021a842069b0f4aa34a91174c220a83204ca149cee0703652a86377b81c0d3279b81c0cf27bb81c0cd27db81c0ca27f381c0c9280b81c0c7282381c0c5283b81c0c4285381c0c2287381c0c0288b81c0bf28a381c0bd28bb81c0bb28db81c0b928fb81c0b6291b81c0b4293b81c0b1296381c0ae299381c0ab29c381c0a829f381c0a42a2381c0a12a5381c09d2a7b81c09a2aa381c0972ac381c0962adb81c0952afb81c0942b1381c0942b2b81c0942b4381c0952b5b81c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13162 :=
  Segment.checked (readColumns 128 0x95381c052294381c04f293381c04d292b81c04a291b81c048290381c09349918e3ce070249244438db81c09148908e30e070241204038ab81c08f478f8e24e07023d1e3d387381c0b75ba391c3b484b81c0b75ba351a3a482b81c0b65b231183847fb81c0cb65ad96c8c460dd5f2e07034d8e36378b81c0da640d4dc8e0668d49ac341700d05cce0700cc9d6e0700cc9e0e0700cc9e8e0700cc9f0e0700d09f8e0700d0a00e0700d0a06e0700d4a0ee0700d8a14e0700dca1ae0700e0a20e0700e4a24e0700e8a2ae0700f0a2ce0700f4a30e0700fca32e070104a36e07010ca38e070114a38e07011ca3ae070128a3ae070130a3ae07013ca3ae070148a36e070154a34e070160a30e07016ca2ae070178a26e070188a20e070198a1ce0701a8a18e0701b8a12e0701c8a0ee0701d8a0ae0701eca04e0701fca00e0702109fce0702249f8e0702389f6e07024c9f2e0702609eee0702789ece0702909e8e0702a89e4e0702c09e0e0702dc9dce0702fc9d6e0703209cae07035480000000000000000000000000000000001a6c016e2ec5c0b8172381c0b7273381c0b6274b81c0b6275381c0b7276381c0b8276b81c0b9277381c0bb277b81c0bd277b81c0c0277381c0c3276381c0c6274b81c0cb272b81c0d02833cdc0d82853ac616e0185b81c0db286381c0d6286b81c0d1287381c0cd287381c0ca287b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨176,184,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13945 :=
  Segment.checked (readColumns 128 0x84b81c0c6284b81c0c3284b81c0c0284b81c0bd284b81c0ba285381c0b8285381c0b5285381c0b3284b81c0b0284b81c0ae284b81c0ab284b81c0a9284381c0a7284381c0a4283b81c0a2283b81c0a0283381c09e282b81c09c282381c09b281b81c099281381c097280b81c09627fb81c09527f381c09327e381c09227d381c09127c381c09027bb81c08f27ab81c08e279b81c08d278381c08d277381c08c276381c08c274b81c08c273b81c08b272381c08b2702305bc8c16ca305aa8d16723458e8e15fa3c57090177b81c0dc56a50df6e070360a0ae070350a1ae070344a28e07033ca34e070330a40e070328a4ae070320a54e070318a5ee070310a66e07030ca70e070304a78e070300a7ee0702fca86e0702f8a8ee0702f8a94e0702f4a9ae0702f4aa0e0702f4aa6e0702f4aace0702f8ab0e0702f8ab4e0702fcabae070300abee070304ac0e070308ac4e070310ac6e070318ac8e07031cacae070324acce07032cacee070334acee070338acee070340ad0e070348acee070350acee070358acee070360acce070368acce070374acae01b23886c4e61b0bac6bef01aebd46b6fa1acc006ad061a943069f131a4c75cce070360e812a76b81c0d1378b81c0cd27ab81c0ca27cb81c0c827e381c0c627fb81c0c5281381c0c3282381c0c2283b81c0c1285381c0bf286b81c0be287b81c0bc289381c0bb28ab81c0b928cb81c0b828e381c0b6290381c0b4292381c0b2294b81c0af297b81c0ad29ab81c0aa29e381c0a82a1b81c0a62a5381c0a32a7b81c0a02aa381c09f2ac381c09d2adb81c09c2afb81c09b2b1381c09b2b2b81c09b2b4381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12868 :=
  Segment.checked (readColumns 128 0x24ae070154a48e070148a44e070261304f390b81c0974b934e3ee0702552a4a38eb81c0944a120e36e07024d264638cb81c09249110e2ce0702452242389b81c09048100e20e070241203f386381c0b85c23d1e3d484381c0b75ba391c3b482381c0b75ba351a3a47fb81c0cc662dd6e8d468e55f0e0703518c38378b81c0db640dcdc8e0668d89ac351700d45cce0700d09d6e0700d09dee0700d09e6e0700d09eee0700d09f6e0700d49fee0700d4a04e0700d8a0ce0700d8a12e0700dca18e0700e0a1ee0700e4a24e0700e8a2ae0700f0a30e0700f4a34e0700fca36e070104a3ae07010ca3ce070114a3ee07011ca40e070124a40e070130a42e070138a42e070144a3ee070150a3ce07015ca38e070168a34e070178a2ee070184a2ae070194a24e0701a0a1ee0701b0a1ae0701c4a14e0701d4a10e0701e4a0ae0701f8a06e07020ca00e07021c9fce0702309f8e0702489f4e07025c9f0e0702749ece07028c9e8e0702a49e4e0702bc9e0e0702d89dce0702f89d4e0703209c8e07035480000000000000000000000000000000000001b4c11702f85c6e0702f09cae0702f09cce0702f09d0e0702f49d2e0702f89d2e0703009d4e0703089d2e0703149d0e0703209cce0703309c8e0703449c0d8180bb4606e3182381c0dc282b81c0d8283381c0d4283b81c0d0284381c0cc284381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨184,192,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14093 :=
  Segment.checked (readColumns 128 0x222e070310a22e070304a22e0702f8a22e0702eca22e0702e0a22e0702d4a22e0702c8a22e0702c0a22e0702b4a22e0702aca20e0702a0a20e070298a20e07028ca1ee070284a1ee07027ca1ce070274a1ae07026ca18e070264a16e07025ca14e070254a12e070250a0ee070248a0ce070244a08e07023ca06e070238a02e0702349fee0702309fae07022c9f6e0702289f2e0702249eee0702249e8e0702209e4e07021c9dee07021c9d8e07021c9d2e07021c9cce07021c9c6e0702209c08816e2205ae89168a285928a160a2c5748c178b81c0db57a40dfae07035d4896382b81c0d4286b81c0d1289b81c0cf28cb81c0cc28fb81c0ca292381c0c8294b81c0c6297381c0c4299381c0c329b381c0c229d381c0c029f381c0c02a0b81c0bf2a2b81c0bf2a4381c0bf2a5b81c0bf2a7381c0bf2a8381c0bf2a9b81c0c02aab81c0c02ac381c0c12ad381c0c22ae381c0c32aeb81c0c52afb81c0c62b0381c0c82b0b81c0ca2b1381c0cc2b1381c0cd2b1b81c0cf2b1b81c0d12b1b81c0d32b1b81c0d52b1b81c0d72b1381c0d82b1381c0da2b0b81c0dc2b0381c0de2afb846bce51ae3a86b6ee1acbcc6acf91aa3f86a3041a6c28693111a1c686712974381c0d8377381c0d2279381c0cf27b381c0cd27cb81c0cb27e381c0c927fb81c0c8281381c0c6282b81c0c5284381c0c3285b81c0c2287381c0c0288b81c0be28a381c0bc28c381c0ba28db81c0b828fb81c0b5292381c0b2294b81c0af297381c0ac29ab81c0a829db81c0a42a0b81c0a02a3b81c09c2a6381c0982a8b81c0952aab81c0942ac381c0932ae381c0932afb81c0932b1381c0932b2b81c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13105 :=
  Segment.checked (readColumns 128 0x256e070160a54e070154a50e07014ca4ce070140a48e070138a44e070130a40e0702552a4938eb81c0944a11ce34e07024d264538bb81c0924910ce28e0702452242388b81c09048100e1ae0702e17090480fd210e0702e1708f478f5206e0702dd6e8e470f11fce07033198b75ba391c3b57bb81c0d5638e8ddee07037192393678e05b038171381c037273b81c037276381c037278b81c03727ab81c03727cb81c03727eb81c037280b81c038282381c038284381c039285b81c03a287381c03b288b81c03c28a381c03e28b381c03f28c381c04128d381c04228e381c04428eb81c04628f381c04828fb81c04b290381c04d290381c04f290b81c052290b81c05528fb81c05828f381c05b28e381c05e28cb81c06128bb81c06528a381c069288b81c06c287381c070285b81c074284b81c079283381c07d281b81c082280b81c08627fb81c08b27e381c09027d381c09527c381c09b27b381c0a027a381c0a6279381c0ac278b81c0b3277b81c0ba276381c0c1274b81c0cb271381c0da2000000000000000000000000000000000006cb045c0bd171b81c0bb273381c0ba274381c0ba275381c0ba275b81c0bb276b81c0bc277381c0bd277b81c0bf277b81c0c2277b81c0c5276b81c0c9274b81c0cd281bd9cae070348e10f070368a16e8186381c0de286b81c0d8287381c0d4287b81c0cf287b81c0cb288381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨184,192,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14131 :=
  Segment.checked (readColumns 128 0x214e07031ca14e070310a16e070304a16e0702f8a16e0702eca16e0702e0a18e0702d4a18e0702cca18e0702c0a18e0702b8a18e0702aca18e0702a4a16e070298a16e070290a16e070288a14e07027ca14e070274a12e07026ca10e070264a0ee07025ca0ce070258a0ae070250a06e07024ca04e070244a00e0702409fee07023c9fae0702389f6e0702349f2e07022c9eee07022c9eae0702289e6e0702249e2e0702209dee0702209d8e07021c9d2e07021c9cee07021c9c8e07021c9c08716ea1c5b087169220594881612245768a178b81c0db58a30dfae07035d5090383381c0d4286b81c0d128a381c0ce28d381c0cb290381c0c9292b81c0c6295381c0c4297b81c0c2299b81c0c029bb81c0be29db81c0bd29fb81c0bc2a1b81c0bb2a3381c0ba2a4b81c0ba2a6381c0ba2a7b81c0ba2a9381c0ba2aab81c0ba2abb81c0bb2ad381c0bc2ae381c0bd2af381c0be2afb81c0bf2b0b81c0c12b1381c0c32b1b81c0c42b2381c0c62b2b81c0c82b3381c0ca2b3381c0cc2b3381c0ce2b3b81c0d02b3b81c0d22b3381c0d42b3381c0d62b3381c0d92b2b81c0db2b2381c0dd2b1b806c4e31b039c6beec1aebc46b6f61acbf06ad021a9c2069f0f1a5461cee07035ce872376381c0d1378381c0cd27a381c0cb27bb81c0c927d381c0c727eb81c0c5280381c0c4281381c0c3282b81c0c2283b81c0c1285381c0bf286b81c0be287b81c0bd289381c0bb28ab81c0b928c381c0b728e381c0b5290381c0b3292b81c0b1295381c0ae298b81c0ab29c381c0a92a0381c0a62a3381c0a32a6381c0a02a8381c09e2aa381c09d2ac381c09c2adb81c09b2afb81c09a2b1381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12889 :=
  Segment.checked (readColumns 128 0x92b81c05b292381c058291b81c056291381c053290381c0994c944e3ee07025d2e4e38eb81c0964b130e36e0702552a4a38c381c0944a120e2ae07024d2646389381c09249110e1ee0702452242385b81c0b95ca452241483b81c0b85c241203f481b81c0cc662e1708f478f95fae07032d923c37bb81c0d6630ecddee070371923a3670e85b039171381c038273b81c038276381c038278381c03827a381c03827c381c03827e381c038280381c039281b81c039283b81c03a285381c03b286b81c03c288381c03d289b81c03e28b381c03f28cb81c04128db81c04228eb81c04428fb81c046290381c048291381c04a291b81c04c291b81c04f292381c051292381c054291b81c057291381c05a290381c05d28f381c06028e381c06428cb81c06828b381c06b289b81c06f288381c073286381c077284b81c07c283381c080282381c085280b81c08a27f381c08f27e381c09427cb81c09927bb81c09f27ab81c0a5279b81c0ab278b81c0b2277381c0b9276381c0c1274b81c0ca271381c0da29147464518190c4c6411018f4346370c18bc344000000000000000000000000000001a6ca16eb0c5c0c1172381c0c0272b81c0bf273b81c0c0274381c0c1274b81c0c2274b81c0c4274b81c0c7274381c0ca273381c0ce271b81c0d327f3cdc0db281ba4608e0182b81c0da283381c0d6283b81c0d2284381c0ce284b81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨184,192,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13912 :=
  Segment.checked (readColumns 128 0x21ae070314a1ae070308a1ce0702fca1ce0702f0a1ce0702e4a1ce0702dca1ce0702d0a1ae0702c4a1ae0702bca1ae0702b0a1ae0702a8a18e07029ca18e070294a16e07028ca16e070284a14e07027ca12e070274a10e07026ca10e070264a0ce07025ca0ae070258a06e070250a04e07024ca00e0702489fee0702449fae0702409f6e07023c9f2e0702389eee0702349eae0702309e6e07022c9e0e07022c9dce07022c9d6e0702289d2e0702289cce07022c9c6e07022c9c08b16e2305ae8c1692345988e16223c57a9015aa485e4e07036d509837eb81c0d7283381c0d4287381c0d128ab81c0cf28db81c0cc290381c0ca293381c0c9295b81c0c7297b81c0c529a381c0c429c381c0c329e381c0c22a0381c0c12a1b81c0c12a3b81c0c12a5381c0c02a6b81c0c02a8381c0c12a9b81c0c12aab81c0c22ac381c0c22ad381c0c32ae381c0c42af381c0c52b0381c0c62b0b81c0c82b1381c0c92b1b81c0cb2b2381c0cd2b2b81c0ce2b2b81c0d02b3381c0d22b3381c0d42b3381c0d52b3381c0d72b2b81c0d92b2b81c0db2b2381c0dd2b1b806c4e21b0b986c0eb1af3c06b8f51ad3e86aeff1aa4146a30b1a6c486911a4a228a7d2874381c0d7377b81c0d2279b81c0ce27bb81c0cc27d381c0ca27f381c0c8280b81c0c6282381c0c5283381c0c3284b81c0c2286381c0c0287b81c0be289381c0bc28b381c0ba28cb81c0b828eb81c0b6290381c0b4292b81c0b1294b81c0ae297b81c0ab29ab81c0a729e381c0a42a1381c0a12a4381c09d2a6b81c09a2a9b81c0972ab381c0962ad381c0952af381c0952b0b81c0942b2381c0942b3b81c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13146 :=
  Segment.checked (readColumns 128 0x254e070158a52e07014ca4ee070140a4ce070138a48e0702592c4b391381c0954a924e40e070251284738eb81c09349914e34e070249244338c381c09148904e28e070241203f388b81c08f478f4e1ae0702dd6e8e470f1212e0702dd6e8e470ed208e07033198b75ba351a3957f381c0ca648e0df0e0703558c37377b81c0dc640d8d9c3516b8d45c4e0700d09cee0700d09d6e0700d09e0e0700d09e8e0700d09f0e0700d09f8e0700d4a00e0700d4a06e0700d8a0ee0700d8a14e0700dca1ae0700e0a20e0700e4a26e0700eca2ae0700f0a2ee0700f8a30e070100a34e070108a36e070110a38e070118a3ae070120a3ae070128a3ce070134a3ce07013ca3ae070148a38e070154a34e070160a30e070170a2ce07017ca26e07018ca22e070198a1ce0701a8a18e0701b8a12e0701c8a0ee0701dca0ae0701eca04e070200a00e0702109fce0702249f8e0702389f4e0702509f2e0702649eee07027c9eae0702949e6e0702ac9e4e0702c49e0e0702e09dae0703009d4e0703289c4e070368800000000000000000000000000000000001aac216f2f45c4e0702ec9cae0702e89cee0702e49d2e0702e89d6e0702e89d8e0702ec9dae0702f49dce0702fc9dce0703089dce0703149d8e0703209d0e0703349c8e070348a0af170368a10e9184b81c0de285381c0d9285b81c0d4286381c0d0286381c0cc286b81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨184,192,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13939 :=
  Segment.checked (readColumns 128 0x20ee070320a0ee070314a0ee070308a0ee0702fca10e0702f0a10e0702e8a10e0702dca10e0702d0a10e0702c8a10e0702bca10e0702b4a10e0702a8a0ee0702a0a0ee070298a0ee070290a0ce070288a0ce07027ca0ae070274a08e070270a06e070268a04e070260a02e07025c9fee0702549fce0702509f8e07024c9f6e0702449f2e0702409eee07023c9ece0702389e8e0702349e4e0702349e0e0702309dae07022c9d6e07022c9d0e07022c9cce0702289c6e0702289c08a16ea2c5b08b169a2c59a8c162a3457c8d15b23c5e4e07036d589337f381c0d7283b81c0d4287381c0d128ab81c0ce28db81c0cc290b81c0c9293381c0c7295b81c0c5298381c0c329ab81c0c229cb81c0c029eb81c0bf2a0b81c0be2a2b81c0bd2a4381c0bc2a5b81c0bc2a7b81c0bc2a9381c0bc2aa381c0bc2abb81c0bc2ad381c0bd2ae381c0be2af381c0bf2b0381c0c02b1381c0c12b1b81c0c32b2b81c0c42b3381c0c62b3b81c0c82b4381c0ca2b4381c0cb2b4b81c0cd2b4b81c0cf2b4b81c0d12b4b81c0d32b4b81c0d52b4b81c0d72b4381c0d92b4381c0dc2b3b81c0de2b33806cae41b1ba46c4ee1b03cc6bcf81ae3f46b3031ab4246a7101a7469cee070358e8f2476b81c0d0378b81c0cc27ab81c0c927c381c0c727db81c0c527f381c0c4280b81c0c2282381c0c1283381c0c0284b81c0bf286381c0bd287381c0bc288b81c0ba28a381c0b928bb81c0b728d381c0b528eb81c0b4290b81c0b1293381c0af295b81c0ad298b81c0aa29cb81c0a82a0b81c0a52a4381c0a32a7381c0a12a9381c09f2ab381c09e2ad381c09d2aeb81c09c2b0b81c09b2b2381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12840 :=
  Segment.checked (readColumns 128 0x24ae070164a48e070158a46e0702693453391381c0994c944e40e07025d2e4e38f381c0964b130e3ae0702552a4938d381c0944a11ce30e07024d264538ab81c0924910ce24e0702452241387b81c0b85c241203f485b81c0b85c23d1e3e483b81c0b75ba391c3c481b81c0cc662dd6e8e470ed5fae0703398a3a37bb81c0d6628e4ddee07037190383670dc5ae361700d85cce0700d49d6e0700d49dee0700d49e6e0700d49eee0700d49f6e0700d49fee0700d8a04e0700d8a0ae0700dca12e0700e0a18e0700e4a1ee0700e8a24e0700eca28e0700f0a2ee0700f8a34e0700fca38e070104a3ae07010ca3ce070114a3ee07011ca40e070128a42e070130a42e07013ca42e070144a40e070150a3ce07015ca38e07016ca34e070178a30e070188a2ae070194a24e0701a4a20e0701b4a1ae0701c4a14e0701d4a10e0701e8a0ae0701f8a06e07020ca00e0702209fce0702349f8e0702489f4e0702609f0e0702789ece0702909e8e0702a89e4e0702c09dee0702e09dae0703009d2e0703289c4e070368800000000000000000000000000000000000001b8c31703045c6e0702fc9cae0702fc9cce0702fc9d0e0703009d0e0703089d2e0703109d2e07031c9d0e0703289cce0703389c6e07034c9c0db1803a8602e0181381c0db281b81c0d6282381c0d2282b81c0cf283381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨176,184,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13813 :=
  Segment.checked (readColumns 128 0x218e070310a18e070304a18e0702f8a18e0702f0a18e0702e4a16e0702d8a16e0702d0a16e0702c4a16e0702bca14e0702b0a14e0702a8a12e0702a0a12e070298a10e070290a0ee070288a0ce070280a0ae070278a0ae070270a06e07026ca04e070264a00e0702609fee07025c9fae0702589f6e0702509f4e07024c9f0e07024c9ece0702489e8e0702449e4e0702409e0e0702409dae07023c9d6e07023c9d0e07023c9cae07023c9c4e0702409be9016e2445b092169a4859c94163a5457e9615ba6055c9c177b81c0dc27e381c0d7282b81c0d4286b81c0d128a381c0cf28d381c0cd290381c0cb293381c0ca295b81c0c8297b81c0c729a381c0c629c381c0c529e381c0c42a0381c0c42a2381c0c32a3b81c0c32a5381c0c32a7381c0c32a8b81c0c42a9b81c0c42ab381c0c52ac381c0c52adb81c0c62aeb81c0c72afb81c0c82b0b81c0c92b1381c0ca2b1b81c0cc2b2381c0cd2b2b81c0cf2b3381c0d12b3381c0d22b3b81c0d42b3b81c0d52b3b81c0d72b3b81c0d92b3381c0db2b3381c0dd2b2b806c8e11b1b986c4ea1b03bc6bcf31ae3e06b4fe1abc0d2c8b2aa42532862a844134832a645d36812a3481367f273b81c0d94ba00ddee070349208237a381c0ce27c381c0cb27e381c0c927fb81c0c7281381c0c5283381c0c4284b81c0c2286381c0c0287b81c0bf289381c0bd28ab81c0bb28cb81c0b928e381c0b7290381c0b5292381c0b2294381c0b0296b81c0ad299b81c0aa29cb81c0a729fb81c0a42a2b81c0a12a5b81c09e2a8b81c09b2ab381c0992ad381c0982aeb81c0962b0b81c0962b2381c0952b3b81c0952b5b81c0962b7381c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13218 :=
  Segment.checked (readColumns 128 0x94b81c050294381c04d293381c04a292381c0944a120e44e07024d2646390381c0924910ce3ce070245224138db81c090480fce30e07023d1e3d38ab81c08e470f0e24e0702351a3a387381c0b65b2311838485381c0b65b2311837482b81c0b65b22d163647fb81c0cb65ad96c8b458d55f2e0703518a34378b81c0da638ccdc8e0660c89aa311700c45cce0700c49d6e0700c09dee0700c09e6e0700c49eee0700c49f6e0700c49fee0700c8a04e0700c8a0ce0700cca12e0700d0a18e0700d4a1ee0700d8a22e0700e0a26e0700e4a2ae0700eca2ce0700f0a30e0700f8a32e070100a34e07010ca34e070114a34e07011ca34e070128a34e070130a34e07013ca30e070148a2ee070154a2ae070164a24e070170a20e070180a1ce07018ca18e07019ca14e0701aca10e0701c0a0ce0701d0a08e0701e0a04e0701f4a00e0702089fce07021c9fae0702309f6e0702449f4e07025c9f0e0702749eee0702889eae0702a49e6e0702bc9e4e0702d89dee0702f89d8e07031c9cae070354800000000000000000000000000000000019ec216d2ec5c0b8171b81c0b7273381c0b6274381c0b6275381c0b6275b81c0b7276381c0b9276b81c0ba277381c0bd277381c0bf276b81c0c2275b81c0c6274381c0cb272b81c0d02813d5c0d8283bb0610e1184381c0db284b81c0d6285381c0d2285b81c0ce285b81c0cb286381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨176,184,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13747 :=
  Segment.checked (readColumns 128 0x82b81c0c7283381c0c4283381c0c1283381c0bf283381c0bc283381c0b9283381c0b7283381c0b4282b81c0b2282b81c0b0282b81c0ad282b81c0ab282381c0a9282381c0a7281b81c0a5281b81c0a3281381c0a1280b81c09f280381c09d27fb81c09c27f381c09a27e381c09927db81c09827cb81c09627c381c09527b381c09427a381c093279381c092278b81c092277b81c091276381c090275381c090274381c08f272b81c08f271b81c08f27023c5ba9016ca405aa91167a4459292160a4c5749515925c5dee0703709f8e07035ca0ce070350a1ce070344a2ae07033ca36e070330a42e070328a4ce070320a56e07031ca60e070314a6ae070310a72e07030ca7ae070304a82e070304a8ae070300a92e0702fca98e0702fca9ee0702fcaa4e0702fcaaae0702fcab0e070300ab4e070300abae070304abee070308ac2e07030cac6e070310ac8e070314acce07031cacee070320ad0e070328ad2e070330ad2e070338ad4e07033cad4e070344ad4e07034cad4e070354ad4e07035cad4e070364ad2e07036cad0e070374ad0e01b3b8c6cae81b23b06c4f11b03d86bcfc1ae4046b3071ab4346a5141a6c79cce070360e892a77381c0d0379381c0cc27b381c0c927d381c0c727eb81c0c5280381c0c3281b81c0c2283381c0c0284b81c0bf285b81c0bd287381c0bc288b81c0ba28a381c0b928bb81c0b728d381c0b628eb81c0b4290b81c0b2292b81c0b0295381c0ae298381c0ab29b381c0a929eb81c0a72a2b81c0a52a5b81c0a32a8b81c0a12ab381c09f2ad381c09e2aeb81c09d2b0b81c09c2b2381c09c2b4381c09b2b5b81c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12928 :=
  Segment.checked (readColumns 128 0x92381c052291b81c0984c140e44e07025d2e4d390b81c0954a928e3ee070251284838eb81c09349918e36e070249244338cb81c09148904e2ce070241203f389b81c08f478f8e20e0702dd6e8e470f1218e0702dd6e8d468e9210e0702dd6e8d468e5208e07032d96b65b231183757fb81c0cb630d8df2e0703518835378b81c0db638d0dc8e0660cc9aa321700c85cae0700c89d4e0700c49dce0700c49e4e0700c49ece0700c89f4e0700c89fce0700c8a02e0700cca0ae0700cca10e0700d0a16e0700d4a1ce0700d8a22e0700e0a28e0700e4a2ce0700e8a30e0700f0a34e0700f8a36e070100a38e070108a3ae070110a3ae07011ca3ce070124a3ce070130a3ce070138a38e070144a36e070150a32e070160a2ce07016ca28e07017ca24e070188a20e070198a1ae0701a8a16e0701b8a12e0701cca0ce0701dca08e0701f0a04e070204a00e0702189fce07022c9f8e0702409f6e0702589f2e07026c9eee0702849eae0702a09e6e0702b89e2e0702d49dee0702f49d6e07031c9cae07035480000000000000000000000000000000000001b0c116faf85c4e0702f09c8e0702ec9cce0702f09cee0702f09d0e0702f89d2e0702fc9d2e0703049d2e0703109d0e0703209cce0703309c8e0703449c0d817f3b8600e5180b81c0dd281381c0d9281b81c0d5281b81c0d1282381c0cd282b81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨176,184,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13698 :=
  Segment.checked (readColumns 128 0x212e070314a10e070308a10e070300a10e0702f4a10e0702e8a10e0702e0a0ee0702d4a0ee0702cca0ee0702c4a0ce0702b8a0ce0702b0a0ae0702a8a08e0702a0a08e070298a06e070290a04e070288a02e070280a00e07027c9fee0702749fce0702709f8e07026c9f6e0702689f2e0702649eee0702609eae07025c9e6e0702589e4e0702549e0e0702509dae0702509d6e07024c9d2e07024c9cee07024c9c8e07024c9c09416f2505b49516ba585a497166a6058e9a16027056c9f10077b81c0db27e381c0d6283381c0d3287381c0d128ab81c0cf28db81c0cd290b81c0cb293b81c0ca296381c0c9298b81c0c829ab81c0c729d381c0c629f381c0c52a1381c0c52a3381c0c52a4b81c0c42a6b81c0c42a8381c0c52a9b81c0c52ab381c0c52ac381c0c62adb81c0c72aeb81c0c72afb81c0c82b0b81c0c92b1b81c0ca2b2b81c0cc2b3381c0cd2b3b81c0ce2b4381c0d02b4381c0d12b4b81c0d32b4b81c0d42b5381c0d62b5381c0d82b4b81c0d92b4b81c0db2b4b81c0dd2b43806cee31b339c6caeb1b1bc06c2f41afbe52e872aebfd34832ad41138812abc29387f2aa4453a7d2a7c61387c2a5481367a29fcbdcee0703652e7b478381c0d1489f4deae070335108237cb81c0ca27eb81c0c8280381c0c6282381c0c4283b81c0c2285381c0c0286b81c0bf288381c0bd289b81c0bb28bb81c0b928d381c0b728eb81c0b5290b81c0b3292b81c0b1294b81c0ae297381c0ac29a381c0a929d381c0a62a0381c0a42a3381c0a12a6b81c09f2a9381c09c2abb81c09a2adb81c0992afb81c0982b1b81c0972b3381c0962b5381c0962b6b81c0962b8381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13263 :=
  Segment.checked (readColumns 128 0x250e070134a4ee07012ca4ce0702512848392381c09349918e44e0702492443390381c09148904e3ce070241203f38db81c08f478f4e30e0702391c3b38ab81c08d468e4e24e0702311837387381c0b65b22d1636485381c0b55aa291434482b81c0cb65ad56a8a450cd600e0703298c3237cb81c0d4620c4de2e0703698c30372381982f26a0bc5c02e172b81c02e275381c02e277381c02e279b81c02e27bb81c02e27d381c02e27f381c02f281381c02f282b81c030284381c031285b81c032287381c033288381c035289381c036289b81c03828ab81c03a28b381c03c28bb81c03e28bb81c04028c381c04228c381c04528c381c04728c381c04a28bb81c04d28b381c05028a381c053289381c056288381c05a287381c05d286381c061285381c065284b81c069283b81c06e282b81c072281b81c076281381c07b280381c08027fb81c08527eb81c08a27e381c09027d381c09527cb81c09b27c381c0a127b381c0a727ab81c0ae279b81c0b5278b81c0bd276b81c0c7273381c0d42000000000000000000000000000000000006c2f05beb8171381c0b7272b81c0b6273b81c0b6274b81c0b6275381c0b7276381c0b8276b81c0ba276b81c0bc276b81c0bf276381c0c2275b81c0c6274381c0ca272381c0d027ebe5c0d82823b460ae3183381c0dc283381c0d7283b81c0d3283b81c0cf284381c0cc284381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨176,184,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13520 :=
  Segment.checked (readColumns 128 0x204e070320a04e070318a04e07030ca04e070300a04e0702f8a04e0702eca04e0702e4a04e0702d8a02e0702d0a02e0702c8a02e0702bca00e0702b4a00e0702aca00e0702a49fee07029c9fce0702949fce07028c9fae0702889f8e0702809f6e07027c9f2e0702749f0e0702709ece07026c9eae0702689e6e0702649e4e0702609e0e07025c9dce0702589d8e0702549d4e0702509d0e0702509cce0702509c8e07024c9c09316fa4c5b69416c2505a895167a58592971612605749a158a7441dee07036c9fae070358a0ce07034ca1ce070344a2ce070338a38e070330a44e070328a50e070324a5ae07031ca64e070318a6ee070314a76e070310a7ee07030ca86e070308a8ee070304a96e070304a9ce070304aa2e070304aa8e070304aaee070304ab4e070304abae070308abee07030cac2e07030cac6e070310acae070314acee07031cad0e070320ad2e070328ad4e07032cad6e070334ad8e07033cad8e070340adae070348adae070350adae070358adae070360ad8e070368ad8e070370ad6e070378ad4e11b4b946d0e91b3bb86caf21b1be06c2fd1afc086b9081acc386ab151a847dcce070360e932a77381c0d0379b81c0cb27bb81c0c827db81c0c627f381c0c4280b81c0c2282381c0c0283b81c0bf285381c0bd286b81c0bc288381c0ba289b81c0b928ab81c0b728c381c0b528e381c0b428fb81c0b2291381c0b0293381c0ae295b81c0ac298381c0aa29bb81c0a829f381c0a62a3381c0a42a6b81c0a22a9b81c0a12abb81c09f2ae381c09e2afb81c09d2b1b81c09d2b3b81c09c2b5381c09c2b6b81c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12989 :=
  Segment.checked (readColumns 128 0x92381c0984c140e46e07025d2e4d391381c0954a928e40e070251284838fb81c09349914e3ae070249244338db81c09148904e32e070241203f38b381c08f478f4e26e0702391c3b388381c0b75ba351a39486b81c0b65b2311838484b81c0b65b22d1636482381c0cb65ad96c8b458d55fee070335863337cb81c0d5618c8de2e0703698c31372381963026a0c05c02f172b81c02f274b81c02f277381c02f279381c02f27b381c02f27cb81c02f27eb81c02f280381c030282381c031283b81c032285381c032286b81c034288381c035289381c03628ab81c03828bb81c03928c381c03b28cb81c03d28d381c03f28db81c04228db81c04428db81c04728db81c04928db81c04c28cb81c04f28c381c05228b381c05528a381c059289381c05c288381c060287381c064286381c068285381c06c284381c071283381c075282381c07a281381c07f280381c08427f381c08927eb81c08e27db81c09427d381c09a27c381c0a027b381c0a627ab81c0ad279381c0b4278381c0bc276381c0c6272b81c0d4200000000000000000000000000000000000006b3085bcbe1702f05c8e0702ec9cae0702ec9cee0702f09d0e0702f49d0e0702fc9d2e0703049d0e0703109cee07031c9cce07032c9c6e0703449c0d817d3c05f8e717eb81c0de27f381c0da27fb81c0d6280381c0d2280b81c0cf281381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨184,192,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13782 :=
  Segment.checked (readColumns 128 0x214e070318a14e07030ca14e070300a14e0702f4a14e0702eca14e0702e0a14e0702d4a14e0702cca14e0702c0a12e0702b8a12e0702aca10e0702a4a10e07029ca0ee070294a0ee07028ca0ce070284a0ae07027ca08e070274a06e07026ca04e070268a02e0702609fee07025c9fce0702589f8e0702549f4e07024c9f2e0702489eee0702489eae0702449e6e0702409e2e07023c9dee07023c9dae0702389d4e0702389cee0702389cae0702389c4e0702389be8f16da3c5ae9016924459a9216324c57c9515b25855a9a179381c0da27f381c0d6283b81c0d3287b81c0d128b381c0ce28e381c0cc291381c0cb293b81c0c9296381c0c7298b81c0c629ab81c0c529d381c0c429f381c0c32a1381c0c32a2b81c0c22a4b81c0c22a6381c0c22a7b81c0c22a9381c0c22aab81c0c32ac381c0c32ad381c0c42ae381c0c52af381c0c52b0381c0c62b1381c0c82b2381c0c92b2b81c0cb2b3381c0cc2b3b81c0ce2b4381c0cf2b4381c0d12b4381c0d32b4b81c0d42b4b81c0d62b4b81c0d82b4381c0da2b4381c0dc2b3b81c0de2b33806cae31b23a06c6ec1b0bc46bef61aebec6b5001ac419248c2aa4312c872a8c4d2e842a646d30822a249dd2e07035d2683478381c0d127a381c0cd27c381c0cb27e381c0c827fb81c0c7281381c0c5282b81c0c3284381c0c2285b81c0c0287381c0be288b81c0bc28a381c0bb28bb81c0b928d381c0b728f381c0b4290b81c0b2293381c0b0295381c0ad298381c0aa29b381c0a729e381c0a42a1b81c0a12a4b81c09e2a7b81c09b2aa381c0992ac381c0982ae381c0972b0381c0962b1b81c0962b3381c0952b4b81c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13188 :=
  Segment.checked (readColumns 128 0x95381c054294381c051293b81c04e292b81c0964b12ce48e0702552a49391381c0944a11ce3ee070249244438eb81c09148908e34e070241204038c381c08f478f8e28e07023d1e3d388b81c0b75ba391c3b486b81c0b75ba351a39484b81c0b65b2311838482381c0cb65ad96c8c460dd5fce0703358a3537c381c0d5620d0ddee0703718e333668cc5ae321700c85cce0700c49d6e0700c49dee0700c49e6e0700c49eee0700c49f6e0700c89fee0700c8a04e0700cca0ce0700d0a12e0700d4a18e0700d8a1ee0700dca22e0700e0a26e0700e8a2ae0700eca2ee0700f4a30e0700fca32e070104a34e07010ca36e070114a36e070120a36e070128a36e070134a34e070140a32e07014ca2ee070158a2ae070164a26e070174a22e070180a1ce070190a18e0701a0a14e0701b0a10e0701c0a0ce0701d4a08e0701e4a04e0701f8a00e07020c9fce0702209f8e0702349f6e0702489f2e0702609f0e0702749ece07028c9eae0702a89e6e0702c09e2e0702dc9dce0703009d6e0703249c4e070368800000000000000000000000000000000001a2c416e2f85c0bb172381c0ba273381c0b9274381c0b9275381c0ba275b81c0bb276381c0bd276b81c0bf276b81c0c1276b81c0c4275b81c0c8274381c0cc272381c0d22813c9c0da2833a460ce0183b81c0da284381c0d5284b81c0d1284b81c0cd285381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨184,192,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13744 :=
  Segment.checked (readColumns 128 0x206e070324a08e070318a08e07030ca08e070300a08e0702f8a08e0702eca08e0702e4a08e0702d8a08e0702d0a08e0702c4a08e0702bca08e0702b0a06e0702a8a06e0702a0a04e070298a04e070290a02e070288a02e070280a00e0702789fee0702709fce07026c9f8e0702649f6e0702609f4e07025c9f0e0702589eee0702509eae07024c9e6e0702489e2e0702449e0e0702449dce0702409d8e07023c9d2e07023c9cee0702389cae0702389c4e0702389be8e16e2385b08f16a23c59c901642445809215ca4c56095179381c0da27f381c0d6283b81c0d3287b81c0d028b381c0ce28eb81c0cc291381c0ca294381c0c8296b81c0c6299381c0c429b381c0c329db81c0c129fb81c0c02a1b81c0c02a3381c0bf2a5381c0be2a6b81c0be2a8b81c0be2aa381c0be2abb81c0be2acb81c0be2ae381c0bf2af381c0c02b0381c0c02b1b81c0c12b2381c0c32b3381c0c42b3b81c0c62b4381c0c72b5381c0c92b5381c0cb2b5b81c0cc2b6381c0ce2b6381c0d02b6381c0d22b6381c0d42b6381c0d62b6381c0d82b5b81c0da2b5b81c0dc2b53806d2e21b43986ccea1b2bbc6c6f41b0be46beff1ae4146b30b1ab4446a31b74381c0d63a5c95dce07033ce7f3479381c0cb37b381c0c827cb81c0c627e381c0c4280381c0c2281381c0c1282b81c0bf284381c0be285b81c0bd286b81c0bb288381c0ba289b81c0b828ab81c0b728c381c0b528db81c0b428fb81c0b2291381c0b0293b81c0ae296381c0ab299381c0a929cb81c0a72a0b81c0a52a4b81c0a32a7b81c0a12aa381c09f2ac381c09e2ae381c09d2b0381c09c2b1b81c09c2b3381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12897 :=
  Segment.checked (readColumns 128 0x92381c057291b81c09a4d150e44e0702653251390b81c0974b938e40e0702592c4c38f381c0954a924e38e070251284738d381c09349914e30e070245224238ab81c09048100e24e070241203f387b81c0b85c23d1e3d486381c0b75ba391c3b484381c0b75ba351a3a481b81c0cb65ad96c8c460e15fce07033d863737bb81c0d6618d8ddee0703718e353668d05ac331700cc5cce0700c89d4e0700c89dce0700c89e4e0700c89ece0700c89f4e0700cc9fce0700cca02e0700d0a08e0700d0a10e0700d4a16e0700d8a1ce0700dca20e0700e0a26e0700e8a2ce0700eca30e0700f4a34e0700fca36e070104a38e07010ca3ae070114a3ce07011ca3ce070128a3ce070130a3ce07013ca3ae070148a36e070154a32e070160a2ee070170a2ae07017ca24e07018ca20e07019ca1ae0701aca16e0701bca12e0701cca0ce0701e0a08e0701f0a04e070204a00e0702189fce07022c9f8e0702449f4e0702589f0e0702709eee0702889eae0702a49e6e0702bc9e2e0702dc9dce0702fc9d4e0703249c4e070368800000000000000000000000000000000000001b4c41703005c4e0702fc9c8e0702fc9cce0702fc9cee0703009d0e0703089d0e0703109d0e0703189cee0703249cae0703389c6e07034c9c0db17ebac5fce017fb81c0dc280381c0d7280b81c0d3281381c0d0281b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨184,192,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13675 :=
  Segment.checked (readColumns 128 0x20ee07031ca0ee070310a0ee070304a0ee0702fca0ee0702f0a0ce0702e4a0ce0702dca0ce0702d0a0ce0702c8a0ae0702c0a0ae0702b4a0ae0702aca08e0702a4a06e07029ca06e070294a04e07028ca02e070284a00e07027c9fee0702789fce0702709fae07026c9f6e0702689f4e0702649f0e07025c9ece0702589e8e0702589e6e0702549e2e0702509dee07024c9dae07024c9d4e0702489d0e0702489cce0702489c6e0702489c09216ea4c5b49316b2505a495166a5858c9815fa6856c9d155a8841e6e0703689fee070358a10e07034ca20e070340a2ee070338a3ae070330a46e07032ca50e070324a5ce070320a64e07031ca6ee070318a76e070314a7ee070310a86e070310a8ee07030ca96e07030ca9ce07030caa2e07030caa8e070310aaee070310ab4e070314ab8e070314abee070318ac2e07031cac6e070320acae070324acce070328acee070330ad2e070334ad4e07033cad4e070340ad6e070348ad6e07034cad6e070354ad8e07035cad6e070360ad6e070368ad6e070370ad4e070378ad2e01b43946cee91b33b46c8f21b13dc6c0fc4b21cabd024c20cab7074ca04ab10d4d1fcaa9144d1f4aa11b4c9f0a912774b81c0d64a9f11e0e0703411a7f37ab81c0cc27cb81c0ca27eb81c0c7280381c0c5281b81c0c3283381c0c2284b81c0c0286381c0be287b81c0bc289381c0bb28ab81c0b928c381c0b728e381c0b528fb81c0b3291b81c0b0293b81c0ae295b81c0ac298381c0a929bb81c0a629eb81c0a42a2381c0a12a5381c09e2a8381c09c2ab381c09a2ad381c0992af381c0982b1381c0972b2b81c0962b4381c0962b6381c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13240 :=
  Segment.checked (readColumns 128 0x252e070144a50e07025d2e4e393381c0964b130e4ae0702552a49391b81c0944a11ce42e070249244438fb81c09148908e3ae070241204038d381c08f478f8e30e0702391c3c38a381c08d468e8e22e0702d96c8c460e121ae0702d96c8c460dd212e0702d96c8b458d5208e07032d96b55aa29143457fb81c0ce610ccdf0e0703598632377b81c0db630c4d983016b0bc5c02f172b81c02f275381c02e277381c02e279381c02f27b381c02f27d381c02f27f381c030280b81c030282b81c031284381c032285b81c033287381c034288381c035289381c03728a381c03928ab81c03a28b381c03c28bb81c03e28c381c04028c381c04328cb81c04528cb81c04828c381c04a28c381c04d28b381c05028a381c053289381c057288381c05a287b81c05e286b81c062285b81c066284b81c06a283b81c06e282b81c072281b81c077281381c07c280381c08127f381c08627eb81c08b27db81c09027d381c09627cb81c09c27bb81c0a227b381c0a827a381c0af279381c0b6278381c0bf276381c0c9271381c0da20000000000000000000000000000000000006caf85c0bb171b81c0ba272b81c0b9273b81c0b9274b81c0ba275381c0bb276381c0bc276381c0be276381c0c1276381c0c4275381c0c8273b81c0cc272381c0d227fbd1c0da281ba8608e0182381c0da282b81c0d6283381c0d2283381c0ce283b81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨184,192,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13529 :=
  Segment.checked (readColumns 128 0x200e070328a00e07031ca00e070314a00e070308a00e0702fca00e0702f4a00e0702e8a00e0702e0a00e0702d4a00e0702cca00e0702c49fee0702bc9fee0702b09fee0702a89fce0702a09fce0702989fae0702909f8e0702889f8e0702849f6e07027c9f2e0702789f0e0702709eee07026c9eae0702689e8e0702649e4e0702609e2e07025c9dee0702589dae0702549d6e0702509d2e07024c9cee07024c9cae07024c9c6e0702489c09216ea485b49216ba4c5a69316725059095160a5c57299158a6c41e6e0703689fee070358a10e070348a20e070340a2ee070338a3ce070330a48e070328a52e070320a5ce070318a66e070314a70e070310a78e07030ca82e070308a8ae070304a90e070300a98e070300a9ee070300aa6e070300aace070300ab2e070300ab6e070300abce070304ac2e070304ac6e070308acae07030cacee070310ad0e070314ad4e07031cad6e070320ad8e070328adae070330adce070334adce07033cadee070344adee07034cadee070354adee07035cadce070364adce07036cadae070374adae01b638c6d6e71b4bb06d0f01b33d46c8fb1b14006bf061ae4306b3131aac71d0e070358e9f2677b81c0cf3a2ccde6e070328deee07031c9f4e0703149fce07030ca02e070304a08e0702fca0ee0702f8a12e0702f0a18e0702eca1ee0702e8a22e0702e0a28e0702dca2ee0702d4a34e0702cca3ae0702c8a40e0702c0a48e0702b8a50e0702b0a5ae0702a8a64e0702a0a74e070298a84e070290a94e070288aa2e070280aad1b8db81c09f3ad4763ae070278ebd1f8fb81c09d3b1381c09d2b2b81c09c2b4b81c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12974 :=
  Segment.checked (readColumns 128 0x92381c09a4d150e46e0702653251391381c0974b938e42e0702592c4c390381c0954a924e3ce070251284738e381c09249110e34e070245224238c381c09048100e2ae07023d1e3e389b81c0b75ba391c3c487b81c0b75ba351a3a486381c0b75ba351a39484381c0b65b2311837481b81c0cb65b198cc160ad96c8b458d9dfce070341823437bb81c0d6610ccddee0703718c323660c45ac311700c05cae0700c09d2e0700bc9dce0700bc9e4e0700bc9eae0700c09f2e0700c09fae0700c0a00e0700c4a06e0700c4a0ee0700c8a14e0700cca18e0700d0a1ee0700d8a24e0700dca28e0700e0a2ce0700e8a30e0700f0a32e0700f8a34e070100a36e070108a36e070114a38e07011ca36e070128a36e070134a34e070140a30e07014ca2ce070158a28e070164a24e070174a20e070184a1ce070194a18e0701a4a14e0701b4a10e0701c4a0ce0701d8a08e0701eca04e0701fca00e0702149fce0702289f8e07023c9f6e0702549f2e07026c9eee0702849ece07029c9e8e0702b89e4e0702d89dee0702f89d6e0703209c4e070364800000000000000000000000000000000000001b0c416fb005c4e0702fc9c8e0702f89cae0702fc9cee0703009cee0703049d0e07030c9d0e0703189cee0703249cae0703349c6e07034c9c0da17d3b45f6e217e381c0dc27eb81c0d827f381c0d427fb81c0d1280381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨176,192,192,224,77824,98304⟩ := (cutF 88064 (cutA 184 (cutF 82944 (cutB 208 b0_ok b1_ok) (cutB 208 b2_ok b3_ok)) (cutF 82944 (cutB 208 b4_ok b5_ok) (cutB 208 b6_ok b7_ok))) (cutA 184 (cutF 93184 (cutB 208 b8_ok b9_ok) (cutB 208 b10_ok b11_ok)) (cutF 93184 (cutB 208 b12_ok b13_ok) (cutB 208 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
