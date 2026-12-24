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
def b0 : Box := ⟨176,184,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14241 :=
  Segment.checked (readColumns 128 0x206e070324a06e070318a06e07030ca08e070300a08e0702f4a0ae0702eca0ae0702e0a0ae0702d4a0ae0702cca0ae0702c0a0ae0702b8a0ae0702b0a0ae0702a4a0ae07029ca0ae070294a08e070288a08e070280a06e070278a04e070270a02e07026ca00e0702649fee07025c9fce0702589fae0702509f6e07024c9f4e0702489f0e0702449ece0702409eae0702389e6e0702349e2e0702349dee0702309d8e07022c9d4e07022c9d0e0702289cae0702289c4e0702289be8916e2245ae891692285968a161a285788b177b81c0dc59a34df8e07035d5690382b81c0d450258e1ae070344a28e070338a36e07032ca40e070320a4ce070318a56e07030ca60e070304a68e0702fca70e0702f4a7ae0702eca80e0702e8a88e0702e4a90e0702e0a96e0702dca9ce0702dcaa2e0702dcaa8e0702dcaaee0702dcab2e0702e0ab8e0702e4abce0702e4ac0e0702e8ac4e0702f0ac8e0702f8acae0702fcacce070304acee07030cad0e070314ad2e07031cad4e070324ad4e07032cad4e070338ad4e070340ad4e070348ad4e070350ad4e070358ad2e070364ad2e07036cad0e070378acee01b33906c8e91b1bb46c2f21afbe06bafd1ad40c6af091aa449cae070360e9f1b76381c0d03a5491e0e07032ce7f3179b81c0c837b381c0c527cb81c0c327e381c0c227fb81c0c0281381c0bf282b81c0be283b81c0bc285381c0bb286381c0ba287b81c0b9289381c0b828a381c0b728bb81c0b628d381c0b428f381c0b3291381c0b1293b81c0af296b81c0ad29ab81c0ac29eb81c0aa2a2b81c0a82a6381c0a62a8381c0a42aa381c0a32ac381c0a22ae381c0a12afb81c0a02b1381c09f2b2b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13173 :=
  Segment.checked (readColumns 128 0x242e070160a40e07026d365538fb81c0994c948e3ce070261305038e381c0974b934e36e0702592c4b38cb81c0954a924e2ee070251284738a381c09349914e24e0702492443387b81c09148904e16e0702e17090480fd20ee0702e1708f478f9206e07033198b75ba391c3c57f381c0cc6630984b75ba391c3b67c381c0d4630e8de0e07036d90393723819a3826b0dc5c037173381c036275381c036277b81c036279b81c03627bb81c03627d381c03627f381c037281381c037282b81c038284381c038286381c039287b81c03a288b81c03b28a381c03d28bb81c03e28d381c04028e381c04128fb81c043290b81c045291b81c047292381c049292b81c04c293381c04e293381c051293381c054292b81c057291b81c05a290b81c05d28fb81c06028e381c06428cb81c06828b381c06c289b81c070287b81c074286381c078284b81c07d283381c081282381c086280b81c08b27f381c09027e381c09627cb81c09b27bb81c0a127ab81c0a7279b81c0ae278381c0b5277381c0bd275381c0c7296c79c8e070354e611319843c65f0b196c1c6590419540865100193bfc64afe1913f8640fe18ebf8634ff18bc006250210000000000000000000000006c31c5bec41703085c6e0703089c8e0703089cae07030c9cce0703149cce07031c9cae0703289c8e0703389c6e0703489c0d917b3c45f4e717db81c0de27eb81c0da27f381c0d6280381c0d3280b81c0cf281381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨176,184,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14071 :=
  Segment.checked (readColumns 128 0x200e070328a00e07031ca00e070310a02e070304a02e0702fca02e0702f0a04e0702e8a04e0702dca04e0702d4a04e0702c8a04e0702c0a04e0702b4a04e0702aca02e0702a4a02e07029ca02e070290a00e070288a00e0702809fee0702789fce0702749fae07026c9f8e0702689f6e0702609f2e07025c9f0e0702589ece0702509eae07024c9e6e0702489e2e0702449e0e0702409dce07023c9d6e07023c9d2e0702389cee0702389cae0702349c4e0702349be8d16e2305b08c16a23459c8d163a345808e15ca3c5dee0703715e9137e381c0d75225ce0ce070350a1ce070344a2ae070338a36e07032ca42e070324a4ee070318a58e070310a62e070308a6ae070300a74e0702fca7ce0702f4a84e0702f0a8ce0702eca92e0702e8a9ae0702e4aa0e0702e4aa6e0702e4aace0702e4ab2e0702e4ab6e0702e8abce0702e8ac0e0702ecac4e0702f0ac8e0702f4acce0702fcacee070304ad0e07030cad2e070310ad4e070318ad6e070320ad8e070328ad8e070330ad8e070338ad8e070344ad8e07034cad8e070354ad8e07035cad6e070364ad6e070370ad4e070378ad2e11b43986ccea1b2bbc6c6f41b0be46beff1aec106b50a1ab44dcae070360ea51c76381c0cf3a6495e0e07032ce87327a381c0c737bb81c0c427db81c0c227f381c0c0280381c0bf281b81c0bd283381c0bc284b81c0bb285b81c0ba287381c0b9288381c0b8289b81c0b628b381c0b528cb81c0b428e381c0b328fb81c0b1291b81c0af294381c0ae297381c0ac29ab81c0ab29f381c0a92a3381c0a72a6b81c0a52a9381c0a42ab381c0a32ad381c0a22aeb81c0a12b0b81c0a02b2381c0a02b3b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12920 :=
  Segment.checked (readColumns 128 0x90381c09b4d958e40e070269345338fb81c0984c140e3ce07025d2e4e38e381c0964b12ce36e0702552a4938cb81c0944a11ce2ee07024d264538a381c0924910ce24e0702452241387b81c0b85c241203f485b81c0b85c23d1e3d483b81c0b75ba391c3c481b81c0cc662dd6e8d468e95fce0703318c3937c381c0d5628e0de2e07036d8e37372381983626a8d45c034172b81c034275381c034277381c034279381c03427b381c03427d381c03427eb81c034280b81c035282381c035283b81c036285b81c037287381c038288381c039289b81c03a28b381c03c28c381c03d28db81c03f28eb81c04128fb81c043290b81c045291381c047291b81c04a291b81c04c292381c04f291b81c052290b81c055290381c05828f381c05b28db81c05f28cb81c06228b381c066289b81c06a288381c06e286b81c072285b81c077284381c07b282b81c080281b81c085280b81c08a27f381c08f27e381c09527d381c09a27c381c0a027b381c0a6279b81c0ad278b81c0b4277381c0bd275b81c0c6272381c0d42944706531719444c6510f1934306490a1914246410818f41c6370718bc206250b10000000000000000000000000006bb1c5bcc31703085c6e0703049c8e0703089cae07030c9cae0703109cae07031c9cae0703289c8e0703349c6e0703489c0d9107bba85f2e017d381c0db27e381c0d727eb81c0d327f381c0d027fb81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨176,184,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14167 :=
  Segment.checked (readColumns 128 0x1f2e0703349f4e0703289f6e0703209f6e0703149f8e0703089f8e0702fc9fae0702f49fae0702e89fce0702e09fce0702d49fee0702c89fee0702c09fee0702b89fee0702ac9fee0702a49fee07029c9fee0702909fce0702889fce0702809fae0702789f8e0702749f6e07026c9f4e0702649f2e0702609f0e0702589eee0702549eae07024c9e8e0702489e4e0702449e2e0702409dee07023c9dae0702389d6e0702349d2e0702349cce0702309c8e07022c9c4e07022c9be8b16da285ae8a168a285968a161a2857a8a177b81c0dc5a22cdf8e07035d588e383381c0d452244e1ce070340a2ae070334a36e070328a42e07031ca4ce070310a58e070304a60e0702fca6ae0702f0a72e0702e8a7ae0702e0a82e0702d8a8ae0702d4a92e0702d0a98e0702cca9ee0702c8aa6e0702c8aaae0702c8ab0e0702c8ab6e0702ccabae0702ccac0e0702d0ac4e0702d4ac8e0702d8acae0702e0acee0702e8ad0e0702f0ad4e0702f8ad6e070300ad6e07030cad8e070314adae07031cadae070324adae070330adce070338adae070340adae07034cadae070354ad8e070360ad8e070368ad6e070374ad4e01b4b906d0e81b33b46caf21b1be06c2fe1af4106b70c72381c0d83ac455d4e07033cea91c77381c0ca3a7c91e2e070318e932d7a381c0c337bb81c0c127d381c0bf27e381c0bd27fb81c0bc281381c0ba282381c0b9283b81c0b8284b81c0b7286381c0b7287381c0b6288381c0b5289b81c0b428ab81c0b328c381c0b328db81c0b228f381c0b1290b81c0b0293381c0af296b81c0ad29cb81c0ac2a244a24e0702ace95158ab81c0aa3a7c5e2ee0702a4ea7198cb81c0a83abc6e36e07029ceb71d8eb81c0a63af47e3ee070298ec52190b81c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13619 :=
  Segment.checked (readColumns 128 0x236e0702793c5b38d381c09c4e160e34e07026d365638cb81c09a4d14ce30e070261305038bb81c0974b938e2ae0702592c4c389b81c0954a928e22e0702512847387b81c09349914e18e0702e5729249111212e0702e572914890920ce0702e1709048101204e07033198b85c241203f57eb81c0ce628f4deee0703558a3c378381c0db638ecdc8e0668e89aa391700e05cae0700e09d2e0700e09dce0700dc9e4e0700dc9eae0700dc9f2e0700dc9fae0700e0a00e0700e0a06e0700e4a0ee0700e4a14e0700e8a1ae0700eca20e0700f0a24e0700f4a2ae0700fca30e070100a34e070108a3ae07010ca3ee070114a42e07011ca46e070124a4ae070130a4ee070138a52e070140a52e07014ca50e070158a4ee070164a4ae070174a46e070180a42e07018ca3ae07019ca34e0701aca2ee0701bca26e0701cca20e0701dca18e0701f0a12e070200a0ce070214a06e070228a00e07023c9fae0702549f6e0702689f0e0702809eae07029c9e6e0702b49e0e0702d49dae0702f4a6b1f75381c0c639c459c8e070354e730d19c4206710419bbfc66cfc19a3e4666f71993d4660f3197bc865af11963c0654ef1943bc64cee1923b8644ee1903bc63aef18dbc0630f118abc8624f31873d4614f8180bfc40000000000000001baca1703205c0c8171381c0c8271381c0ca271b81c0cc271381c0cf271381c0d3270364401d4e5178b81c0de279b81c0da27ab81c0d727bb81c0d427c381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨176,184,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13965 :=
  Segment.checked (readColumns 128 0x7b381c0cf27bb81c0cc27bb81c0c927c381c0c627cb81c0c427cb81c0c127d381c0bf27d381c0bc27d381c0b927db81c0b727db81c0b527db81c0b227db81c0b027db81c0ad27db81c0ab27db81c0a927db81c0a727db81c0a427d381c0a227cb81c0a127cb81c09f27c381c09d27bb81c09c27b381c09a27a381c099279b81c097279381c096278381c095277b81c094276b81c093276381c092275381c091274381c090273381c08f271b81c08f2702385bc8e16da385b08d169a3459c8d163a345808d15ca385dee070371609037eb81c0d753a4ce0ce07034ca1ce070340a2ae070334a38e070328a44e070320a4ee070314a5ae07030ca64e070300a6ce0702f8a76e0702f0a7ee0702e8a86e0702e0a8ee0702dca94e0702d8a9ce0702d4aa2e0702d4aa8e0702d0aaee0702d0ab4e0702d0abae0702d4abee0702d4ac2e0702d8ac8e0702dcacce0702e0acee0702e8ad2e0702f0ad4e0702f8ad6e070300adae070308adae070310adce070318adee070320adee070328adee070334ae0e07033cae0e070344adee070350adee070358adee070364adce07036cadae070378ad8e11b5b946d4ea1b43bc6cef41b2be46c6ff1b04146bd0e72b81c0d83ad459d6e07033cead1e77b81c0c93a8c99e4e070318e972f7ab81c0c237c381c0c027db81c0be27f381c0bc280381c0bb281b81c0b9283381c0b8284381c0b7285b81c0b6286b81c0b5288381c0b4289381c0b328a381c0b228bb81c0b228cb81c0b128e381c0b028fb81c0af291b81c0ae293b81c0ad296b81c0ac29cb81c0ab2a2c4a24e0702a8e99168b381c0a93a8c6230e0702a0eab1a8d381c0a83acc7238e07029cebb1e8f381c0a63b048240e070298ec92291381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13372 :=
  Segment.checked (readColumns 128 0x8db81c09d4e964e34e07026d365638d381c09a4d150e32e070265325138c381c0974b938e2ee0702592c4c38ab81c0954a928e26e0702512847388b81c09349914e1ee0702492443386381c0b95ca452241484b81c0b85c2412040483381c0b85c23d1e3e481381c0cc662dd6e8e470f15fae07033d863b37bb81c0d5620e8de0e07036d8c39372381983826a8dc5c036172381c036274b81c035276b81c035278b81c03527ab81c03527c381c03527e381c03527fb81c036281b81c036283381c037284b81c038286381c039287381c03a288b81c03b28a381c03c28b381c03e28cb81c04028db81c04128eb81c04328fb81c045290b81c047291b81c04a292b81c04c293b81c04f293381c051292b81c054291b81c057291381c05b28fb81c05e28eb81c06228d381c06528bb81c06928a381c06d288b81c071287381c076285b81c07a284381c07f282b81c084281381c089280381c08e27eb81c09427db81c09927c381c09f27b381c0a627a381c0ac278b81c0b4277381c0bc275b81c0c6299c6dc8e070350e6b1219ac346690919a41066501198bf8660fc197be865af81963dc654f61943d464ef5192bd0646f4190bd063cf418e3d0634f518bbd8628f7188be461afb1834004000000000000000001b8c91703205c0c7171381c0c8271381c0c9271381c0cc271381c0cf271381c0d32703644001dae0178381c0dc279381c0d827a381c0d527ab81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨184,192,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14206 :=
  Segment.checked (readColumns 128 0x80381c0cb280381c0c8280b81c0c5280b81c0c2281381c0bf281381c0bd281b81c0ba281b81c0b7281b81c0b5281b81c0b2281b81c0b0282381c0ad282381c0ab281b81c0a9281b81c0a6281b81c0a4281b81c0a2281381c0a0281381c09e280b81c09c280381c09a27fb81c09827f381c09727eb81c09527db81c09427d381c09327c381c09127bb81c09027ab81c08f279b81c08e279381c08d278381c08c276b81c08b275b81c08b274b81c08a273b81c08a272381c0892702245bc8916d2205ac88168220592891612245768a179381c0db59230dfce07035d528f383b81c0d34fa54e1ee070340a2ce070334a38e070328a44e07031ca4ee070314a58e070308a62e070300a6ce0702f8a74e0702f0a7ce0702e8a84e0702e4a8ce0702e0a92e0702dca98e0702d8aa0e0702d8aa6e0702d8aace0702d8ab0e0702d8ab6e0702d8abae0702dcabee0702e0ac4e0702e4ac6e0702e8acae0702f0acce0702f8ad0e070300ad2e070308ad4e070310ad6e070318ad6e070320ad8e070328ad8e070330ad8e07033cad8e070344ad8e07034cad8e070354ad6e070360ad6e070368ad4e070374ad2e01b438c6cee71b2bb06c6f11b13d86c0fc1aec046b7081abc41cce070358ea71976381c0cf3a7485e0e070328e912b79b81c0c737b381c0c527cb81c0c327e381c0c127fb81c0bf280b81c0be282381c0bd283b81c0bc284b81c0bb286381c0ba287381c0b9288381c0b8289b81c0b628b381c0b528c381c0b428e381c0b228fb81c0b1292381c0af294b81c0ad297b81c0ab29cb81c0aa2a1381c0a82a4b81c0a62a745e2ee070294ea5198cb81c0a33ab381c0a22ad381c0a12af381c0a02b0b81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13258 :=
  Segment.checked (readColumns 128 0x240e0702793c5c390381c09d4e964e3ee07026d365638f381c09a4d150e3ae070265325138e381c0984c13ce34e0702592c4c38c381c0954a928e2ce0702512848389b81c09349918e22e0702492444387381c0b95ca452242485381c0b85c2412040483381c0b85c241203f481381c0cc662e1708f478f55fae07033d883c37bb81c0d6628ecddee070371903a3670e45ae381700e05cce0700dc9d4e0700dc9dee0700dc9e6e0700dc9ece0700dc9f4e0700dc9fce0700dca02e0700e0a0ae0700e0a10e0700e4a16e0700e8a1ce0700eca22e0700f0a28e0700f4a2ce0700fca32e070100a38e070108a3ce070110a40e070118a46e070120a48e070128a4ae070130a4ce07013ca4ee070144a4ce070150a4ae07015ca46e070168a42e070178a3ee070184a38e070194a32e0701a0a2ce0701b0a26e0701c0a20e0701d4a18e0701e4a12e0701f4a0ce070208a06e07021ca02e0702309fce0702449f8e07025c9f2e0702709eee0702889e8e0702a49e4e0702bc9e0e0702dc9dae0702fc9d2e070324a5f1971381c0da398c446610c197c2065d05196c04656ff1953f4650fc1933ec648fa1913e863efa18ebec634fb18b3f4624ff18640c400000000000000000000001b2ca1703185c4e0703149c6e0703149c8e0703189cae07031c9cae0703249cae0703309c8e07033c9c4e0703509c0db17b3b45f0e317d381c0dd27db81c0d927eb81c0d527f381c0d127fb81c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨184,192,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14118 :=
  Segment.checked (readColumns 128 0x7b381c0d027bb81c0cd27bb81c0ca27c381c0c727cb81c0c427d381c0c227d381c0bf27db81c0bc27db81c0ba27e381c0b727e381c0b527eb81c0b227eb81c0b027eb81c0ad27eb81c0ab27eb81c0a827eb81c0a627eb81c0a427eb81c0a227e381c0a027e381c09e27db81c09c27d381c09a27cb81c09927c381c09727bb81c09627ab81c09427a381c093279b81c092278b81c090277b81c08f277381c08e276381c08d275381c08d274381c08c272b81c08b271b81c08b2702285ba8a16d2285aa891682245928916122457689179381c0db5922cdfce070359568d383b81c0d351a44e1ee070340a2ce070330a3ae070324a44e070318a50e07030ca5ae070300a64e0702f8a6ce0702eca76e0702e4a7ee0702dca86e0702d4a8ee0702cca94e0702c8a9ce0702c4aa2e0702c4aa8e0702c0aaee0702c0ab4e0702c4ab8e0702c4abee0702c8ac2e0702ccac6e0702d0acae0702d4acee0702dcad0e0702e4ad4e0702ecad6e0702f4ad8e0702fcadae070304adce070310adce070318adee070320adee07032cadee070334adee07033cadee070348adee070350adce07035cadce070364adae070370ad8e01b5b886d4e71b43b06cef11b2bdc6c6fd1b0c0c6bd0c73381c0d63adc51d6e070338eb11b77381c0c93a9c89e2e070314e9d2a7a381c0c33a34d1eee070300df2e0702f89f8e0702f49fce0702eca02e0702e8a08e0702e4a0ce0702e0a12e0702dca16e0702d8a1ae0702d4a20e0702d0a24e0702cca28e0702cca2ce0702c8a32e0702c4a36e0702c0a3ce0702bca44e0702b8a4ee0702b4a60e0702b0a7f0f87b81c0ab3a3c4e26e0702a8e99168b381c0a93a8c6230e0702a0eab1a8d381c0a73acc7238e07029cebb1e8f381c0a63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13709 :=
  Segment.checked (readColumns 128 0x8d381c0a050180e34e07027d3e5d38d381c09d4e968e32e070271385738c381c09a4d150e2ee070265325238b381c0984c13ce28e07025d2e4d389b81c0964b12ce22e0702552a49387381c0ba5d2512847485b81c0ba5d24d2645484381c0b95ca492443482b81c0cd66ae5729148905602e070321884037e381c0d1610f8dece07035d883d377381c0dc638f0d9a3b16b8e85c039172b81c039274b81c039277381c038278b81c03827ab81c03827cb81c03827e381c039280381c039281b81c039283381c03a284b81c03b286381c03c287b81c03d289381c03e28a381c03f28bb81c04128cb81c04228e381c04428f381c046290381c048291b81c04a292b81c04c293b81c04f294b81c051294b81c054294381c057293b81c05a292b81c05d291b81c061290b81c06428f381c06828d381c06c28bb81c070289b81c074288381c078286381c07c284b81c081283381c086281b81c08b280381c09027eb81c09627d381c09b27bb81c0a127ab81c0a8279381c0af278381c0b629949ddae0702f8e6d1c74b81c0c939c44dc4e070368e730b19cc186710219bbf466cfa19abdc666f51993cc662f1197bc065cef1963b8654ed1943b064eec192bb0646ec1903b063cec18e3b4632ee18b3b8628f01883c461af31843d8600fd100000000000000006f3345c0cb17032c5c4e0703309c4e0703389c4e0703449c0d5170370401d2e2177b81c0dd278b81c0da279b81c0d627ab81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨184,192,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14035 :=
  Segment.checked (readColumns 128 0x7eb81c0cc27f381c0c927f381c0c627f381c0c327fb81c0c127fb81c0be27fb81c0bb280381c0b9280381c0b6280381c0b4280381c0b1280381c0af280381c0ad280381c0aa280381c0a8280381c0a627fb81c0a427fb81c0a227f381c0a027f381c09e27eb81c09c27e381c09b27d381c09927cb81c09827c381c09627bb81c09527ab81c09427a381c092279381c091278381c090277381c08f276381c08e275381c08e274381c08d273381c08d272381c08c2702305bc8c16da305ae8c1692305988c162a3057c8d15ba385e6e0703695a9037fb81c0d651258e10e07034ca20e070340a2ee070334a3ae070328a46e070320a50e070314a5ae07030ca64e070304a6ee0702fca76e0702f4a7ee0702f0a86e0702eca8ee0702e8a96e0702e4a9ce0702e0aa2e0702e0aa8e0702e0aaee0702e0ab4e0702e0abae0702e0abee0702e4ac2e0702e8ac6e0702ecacae0702f0acee0702f8ad0e0702fcad4e070304ad6e07030cad8e070314adae07031cadae070324adce07032cadce070334adce07033cadce070348adce070350adce070358adae070360adae07036cad8e070374ad6e01b53906d2e81b3bb46ccf21b23dc6c4fd1b040c6bb091ad449cee070358ead1a76381c0ce3a8c89e0e070328e952c7a381c0c637bb81c0c427d381c0c227eb81c0c0280381c0be281b81c0bd282b81c0bb284381c0ba285b81c0b9286b81c0b8287b81c0b7289381c0b628a381c0b528bb81c0b328d381c0b228eb81c0b1290381c0af292b81c0ad294b81c0ac298381c0aa29cb81c0a92a1b81c0a72a5c562ae070294ea1188c381c0a43aa46a34e07028ceb11c8e381c0a23ae47a3ce070284ebee070280ac72190b81c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12996 :=
  Segment.checked (readColumns 128 0x240e0702753a5a390381c09c4e15ce3ee070269345438f381c0994c948e3ae070261304f38db81c0964b130e34e0702552a4a38c381c0944a120e2ce07024d2646389b81c09249110e22e0702452242387381c0b85c2412040485381c0b85c23d1e3e483b81c0b85c23d1e3d481381c0cc6630984b75ba391c3b67eb81c0d0618e8deee0703598839377b81c0dc638e0d9a3716b8d85c035172b81c035275381c035277381c034279381c03427b381c03527cb81c03527eb81c035280381c036282381c036283b81c037285381c038286b81c039288381c03a289b81c03b28ab81c03d28c381c03e28d381c04028eb81c04228fb81c044290b81c046291381c048291b81c04a292381c04d292381c04f291b81c052291381c055290381c05828f381c05c28e381c05f28cb81c06328b381c067289b81c06b288381c06f287381c073285b81c077284381c07c282b81c081281b81c085280381c08b27f381c09027e381c09527cb81c09b27bb81c0a127ab81c0a8279b81c0ae278381c0b6277381c0be275381c0c8271381c0da295c606551419543c6530c19442464d061924146450419040c63d0318dc0c6310418a4144000000000000000000000000001b0ca1703185c0c5171b81c0c5272381c0c5272381c0c7272b81c0c9272381c0cb272381c0cf271381c0d427036c41eae617bb81c0de27cb81c0da27d381c0d627db81c0d227eb81c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨184,192,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13918 :=
  Segment.checked (readColumns 128 0x79b81c0d127a381c0ce27a381c0cb27ab81c0c927b381c0c627b381c0c327bb81c0c127bb81c0be27c381c0bc27c381c0b927cb81c0b727cb81c0b427cb81c0b227cb81c0af27d381c0ad27d381c0ab27cb81c0a827cb81c0a627cb81c0a427cb81c0a227c381c0a027bb81c09f27b381c09d27ab81c09b27a381c09a279b81c098279381c097278b81c096277b81c094277381c093276381c092275381c091274b81c090273b81c08f272381c08f271381c08e2702385ba8d16d2345ac8d1692345988c162a3057c8c15c2345e6e0703695e8f37fb81c0d652a4ce10e07034ca20e07033ca2ee070330a3ae070328a46e07031ca52e070310a5ce070308a66e0702fca70e0702f4a78e0702eca80e0702e4a88e0702dca90e0702d8a98e0702d4a9ee0702d0aa4e0702ccaace0702ccab2e0702ccab6e0702ccabce0702ccac0e0702d0ac6e0702d4acae0702d8acee0702dcad2e0702e4ad4e0702ecad8e0702f0adae0702f8adce070304adee07030cae0e070314ae0e07031cae2e070324ae2e070330ae2e070338ae2e070340ae2e07034cae2e070354ae0e070360ae0e070368adee070374adce01b6b906d8e81b5bb46d2f31b3be06cafe1b1c146c10d73381c0d53aec55d6e070334eb51c77b81c0c83ab48de4e070314ea12b7ab81c0c23a44d5f0e0702fcdf6e0702f49fae0702f0a00e0702e8a04e0702e4a0ae0702dca10e0702d8a14e0702d4a1ae0702d0a1ee0702cca22e0702c8a26e0702c8a2ce0702c4a30e0702c0a34e0702bca3ae0702b8a40e0702b4a46e0702b0a4ee0702aca60e0702a8a811088381c0aa3a445228e0702a4e9d178bb81c0a83a9c6632e0702a0eaf1b8db81c0a73adc763ae070298ebf1f8fb81c0a63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13460 :=
  Segment.checked (readColumns 128 0x8d381c09f4f978e34e0702793c5b38d381c09c4e160e32e07026d365538c381c0994c948e2ee070261305038b381c0974b934e28e0702592c4b389b81c0954a924e22e0702e974934991921ce0702e5729249111218e0702e572924910d210e0702e572914890520ae07033198b85c241203f580b81c0ca608f8df8e070345823c37b381c0d7618ecddce0703718c3a3668e45ac381700dc5cae0700dc9d2e0700d89dae0700d89e2e0700d89e8e0700d89f0e0700d89f6e0700d89fee0700dca04e0700dca0ae0700e0a10e0700e4a16e0700e8a1ce0700eca22e0700f0a26e0700f4a2ce0700fca30e070100a34e070108a3ae070110a3ee070118a42e070120a46e070128a4ae070134a4ce07013ca4ce070148a4ae070154a48e070160a44e07016ca40e07017ca3ae070188a34e070198a2ee0701a8a28e0701b8a22e0701c8a1ce0701d8a16e0701eca10e070200a0ae070214a04e0702289fee07023c9fae0702509f4e0702689f0e0702809eae07029c9e6e0702b89e0e0702d49dae0702f8a5f2474b81c0c839a461c4e070368e6d1019ac2c6690719a408666ff198bf0660fa197be065cf61963d4656f4194bcc64ef2192bc8646f1190bc463ef118ebc4636f218c3cc62cf3189bd461ef6185be060cfc10000000000000000006f3305c0cb17032c5c4e0703309c4e0703389c4e0703449c0d517036c4001d6e0177381c0db278381c0d7279381c0d42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨176,184,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13890 :=
  Segment.checked (readColumns 128 0x7eb81c0cb27eb81c0c827eb81c0c627f381c0c327f381c0c027f381c0be27f381c0bb27f381c0b927f381c0b627f381c0b427f381c0b227f381c0af27f381c0ad27f381c0ab27f381c0a927eb81c0a727eb81c0a527e381c0a327db81c0a127d381c09f27cb81c09e27c381c09c27bb81c09b27b381c09927a381c098279b81c097278b81c096278381c095277381c094276381c093275381c092274381c092273381c091272381c0912702405be9016e2405b09016a2405a0901652445869115da4856a94178381c0db54a60dfae07035ca0ee07034ca1ee070340a2ce070338a38e07032ca44e070324a50e07031ca5ae070314a64e07030ca6ee070304a76e070300a7ee0702f8a86e0702f4a8ee0702f0a96e0702f0a9ce0702ecaa2e0702ecaaae0702ecab0e0702ecab4e0702ecabae0702ecabee0702f0ac4e0702f4ac8e0702f8acce0702fcacee070300ad2e070308ad4e070310ad6e070314ad8e07031cadae070324adce07032cadce070334adce07033cadee070344adee07034cadce070358adce070360adce070368adae070374ad8e01b5b886d4e71b4bac6cef01b2bd46c6fa1b0c006bf061ae4306b31473381c0d83aa475dae07033ce9f2678b81c0ca3a34c9eae070318df0e0703109f8e0703049fee0702fca04e0702f8a0ae0702f0a0ee0702eca14e0702e4a1ae0702e0a1ee0702dca24e0702d8a2ae0702d4a2ee0702d0a34e0702c8a3ae0702c4a42e0702bca4ae0702b8a52e0702b0a5ce0702aca6ce0702a4a7ee0702a0a90e070298a9f178bb81c0a53a9c6632e070290eb11c8e381c0a33ae47a3ce070288ebee070284ac6e070280acce070280ad32492381c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12716 :=
  Segment.checked (readColumns 128 0x90381c09a4d150e3ee070265325138f381c0974b938e3ae0702592c4c38e381c0954a924e34e070251284738cb81c09349914e2ee070245224238a381c09048100e24e07023d1e3e387b81c0b85c23d1e3d485b81c0b75ba391c3b484381c0b75ba351a39481b81c0cb65ad96c8c460e15fce070339863737c381c0d5620d8de2e07036d8c34372381983426a8cc5c032172b81c032274b81c032276b81c031278b81c03127ab81c03127cb81c03227eb81c032280381c032281b81c033283b81c034285381c035286b81c036287b81c037289381c03828ab81c03a28bb81c03b28cb81c03d28e381c03f28f381c04128fb81c043290381c045290b81c048290b81c04a290b81c04d290381c05028fb81c05328eb81c05628db81c05928c381c05d28b381c06028a381c064288b81c068287381c06c286381c071285381c075283b81c07a282b81c07e281b81c083280b81c08827f381c08e27e381c09327d381c09927c381c09f27b381c0a527a381c0ac279381c0b4277b81c0bc276381c0c6272b81c0d420000000000000000000000000000000000000006ab1c5bac31703045c4e0703049c8e0703049cae0703089cae0703109cae0703189cae0703249c8e0703349c4e0703489c0d91078bbc5eae017bb81c0dc27cb81c0d827d381c0d527db81c0d127e381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨176,184,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13768 :=
  Segment.checked (readColumns 128 0x1e6e0703409e6e0703389e8e07032c9eae0703209eae0703189ece07030c9ece0703049ece0702f89eee0702f09eee0702e49eee0702dc9eee0702d09eee0702c89eee0702c09eee0702b49eee0702ac9eee0702a49eee07029c9ece0702949ece07028c9eae0702889e8e0702809e6e0702789e4e0702749e2e0702709e0e0702689dce0702649dae0702609d6e07025c9d4e0702589d0e0702549cce0702509c8e07024c9c4e07024c9c09216f2485b69116ba445a891167a4459291161a445789115aa485e0e07036d569537eb81c0d7283b81c0d3287b81c0d028b381c0cd28eb81c0cb291b81c0c8294b81c0c6297381c0c3299b81c0c129bb81c0bf29e381c0bd2a0381c0bc2a2381c0ba2a4381c0b92a6381c0b82a7b81c0b72a9b81c0b72ab381c0b62acb81c0b62ae381c0b62af381c0b72b0b81c0b72b1b81c0b82b2b81c0b92b3b81c0ba2b4b81c0bb2b5b81c0bd2b6381c0bf2b6b81c0c12b7381c0c32b7b81c0c52b8381c0c72b8b81c0c92b8b81c0cb2b8b81c0cd2b9381c0d02b9381c0d22b8b81c0d42b8b81c0d72b8b81c0d92b8381c0dc2b7b806dce21b6b986d8eb1b53c06d2f51b3bec6cb011b1c1c6c10f72b81c0d73ae45dd8e070338eb11f78381c0c93aa49de6e070314e9b307b381c0c237cb81c0bf27e381c0bd27fb81c0bb281381c0b9282b81c0b8283b81c0b7285381c0b5286381c0b4287b81c0b3288b81c0b228a381c0b228b381c0b128c381c0b028db81c0af28f381c0ae290b81c0ad292381c0ac294381c0ab297381c0aa29cb81c0a92a344e26e0702a4e9b168b381c0a83a946632e07029ceaf1b8db81c0a73adc763ae070298ebf1f8fb81c0a63b148642e070294ecd2391b81c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13109 :=
  Segment.checked (readColumns 128 0x8db81c09c4e15ce34e070269345438d381c0994c944e32e070261304f38c381c0964b130e2ee0702552a4a38ab81c0944a11ce26e07024d2645388b81c0924910ce1ee0702e5729148905218e0702e17090480fd212e0702e1708f478f520ce07033198b75ba391c3c581381c0cc6631d8ec562b0984b75ba351a3a87eb81c0cf608e4df0e0703598638378381c0db630d8dc8e0658d49a83516f8d05c8e0700cc9d0e0700cc9d8e0700cc9e0e0700cc9e8e0700cc9f0e0700cc9f6e0700cc9fce0700d0a04e0700d0a0ae0700d4a10e0700d8a16e0700dca1ae0700e0a20e0700e4a26e0700e8a2ae0700f0a2ee0700f4a34e0700fca38e070104a3ce07010ca40e070114a42e070120a46e070128a48e070134a46e07013ca44e070148a40e070158a3ce070164a38e070170a34e070180a2ee070190a28e07019ca24e0701b0a1ee0701c0a18e0701d0a14e0701e4a0ee0701f4a0ae070208a04e070220a00e0702349fae0702489f6e0702609f2e0702789eee0702949e8e0702b09e4e0702cc9dee0702ec9d6e0703149cae070350a611819844c6610f197c2865d07196c1065902195c00652fe1943f464cfc1923ec646fb190be863efa18e3e8634fb18bbec628fc188bf861b0110000000000000000000006e3245c0c717031c5c4e07031c9c4e0703249c4e07032c9c4e07033c9c0d31703644001cee3176b81c0de277b81c0da278b81c0d7279381c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨176,184,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13710 :=
  Segment.checked (readColumns 128 0x1f4e0703309f4e0703289f4e07031c9f6e0703109f6e0703089f6e0702fc9f6e0702f49f6e0702ec9f6e0702e09f6e0702d89f6e0702d09f6e0702c49f4e0702bc9f4e0702b49f4e0702ac9f2e0702a49f2e07029c9f0e0702949f0e07028c9eee0702889ece0702809e8e07027c9e6e0702749e4e0702709e0e07026c9dee0702689dce0702649d8e0702609d4e07025c9d2e0702589cee0702549cae0702549c4e0702509c09416f2505b69416c2505a89416825059694162a5457c9615b26055c9a178381c0db27eb81c0d6283b81c0d3287b81c0d028bb81c0ce28eb81c0cb291b81c0c9294b81c0c7297381c0c5299b81c0c429c381c0c229e381c0c12a0b81c0c02a2b81c0bf2a4b81c0be2a6381c0bd2a8381c0bd2a9b81c0bc2ab381c0bc2acb81c0bc2ae381c0bd2afb81c0bd2b0b81c0be2b1b81c0be2b3381c0bf2b4381c0c02b4b81c0c22b5b81c0c32b6381c0c52b6b81c0c62b7381c0c82b7b81c0ca2b8381c0cc2b8381c0ce2b8381c0d02b8b81c0d22b8b81c0d42b8b81c0d62b8381c0d82b8381c0db2b7b81c0dd2b73806dae41b63a06d6ec1b4bc46d0f61b33f06c9011b0c1c6bd0d1adc55cce07035ceaf1e76b81c0ce3a8c9de4e070324e93337b381c0c637cb81c0c327eb81c0c0280381c0be281b81c0bc283381c0bb284b81c0b9285b81c0b8287381c0b7288b81c0b6289b81c0b428b381c0b328cb81c0b228e381c0b128fb81c0af291381c0ae293381c0ac295381c0ab297b81c0a929b381c0a82a0381c0a72a4b81c0a52a846230e070290eab1a8d381c0a33acc7238e070288ebb1e8f381c0a13b0c8240e070284ecb2291381c0a03b449248e070280ed72592b81c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12770 :=
  Segment.checked (readColumns 128 0x90381c0994c948e3ee070261304f38f381c0964b130e3ae0702552a4a38e381c0944a11ce34e07024d264538cb81c09148908e2ee070241204038a381c08f478f8e24e0702dd6e8e470f121ee0702dd6e8e470ed216e0702dd6e8d468e5210e0702d96c8c460dd206e07032d96b65b22d163657f381c0ce610d4df0e0703558433378b81c0db628c8dc8e0658c49a83116f8c05c8e0700c09d2e0700bc9dae0700bc9e2e0700bc9eae0700bc9f0e0700bc9f8e0700c09fee0700c0a06e0700c4a0ce0700c8a12e0700cca18e0700d0a1ce0700d4a22e0700d8a26e0700e0a2ce0700e4a30e0700eca34e0700f4a38e0700fca3ce070104a3ce07010ca3ee070118a3ee070120a3ee07012ca3ce070138a38e070144a34e070150a30e07015ca2ce07016ca28e07017ca24e07018ca1ee07019ca1ae0701aca16e0701bca12e0701d0a0ee0701e0a0ae0701f4a06e070208a02e07021c9fee0702349fae0702489f6e0702609f2e0702789eee0702909eae0702ac9e6e0702cc9e0e0702ec9d8e0703149cae0703508000000000000000000000000000000000000001a8c716eb0c5c0c1171381c0c0271b81c0c1272381c0c2272b81c0c4272b81c0c6272b81c0c9272381c0cd271381c0d2270360401e4e117ab81c0dd27b381c0d927c381c0d627cb81c0d227d381c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨176,184,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13544 :=
  Segment.checked (readColumns 128 0x77b81c0d2278381c0d0278381c0cd278b81c0cb278b81c0c8279381c0c5279381c0c3279b81c0c0279b81c0be279b81c0bc279b81c0b9279b81c0b7279b81c0b5279b81c0b2279b81c0b0279b81c0ae279b81c0ac279b81c0aa279381c0a8279381c0a6278b81c0a5278381c0a3277b81c0a2277381c0a0276b81c09f276381c09d275381c09c274b81c09b274381c09a273381c099272381c098271b81c09727025c5be9616e2585b29516b2545a695167a545949516225857c9615ba5c56098178381c0db27f381c0d6283b81c0d3288381c0d028bb81c0cd28f381c0cb292381c0c8295381c0c6297b81c0c429a381c0c229cb81c0c029eb81c0bf2a1381c0bd2a3381c0bc2a5381c0bb2a6b81c0ba2a8b81c0b92aa381c0b92abb81c0b82ad381c0b82aeb81c0b82b0381c0b82b1b81c0b92b2b81c0b92b3b81c0ba2b4b81c0bb2b5b81c0bd2b6b81c0be2b7381c0c02b7b81c0c22b8381c0c42b8b81c0c62b9381c0c82b9b81c0ca2b9b81c0cc2b9b81c0ce2ba381c0d12ba381c0d32b9b81c0d52b9b81c0d82b9b81c0da2b9381c0dd2b8b806e0e31b7ba06dcec1b63c46d6f71b4bf06cf021b2c206c51072b81c0d73af461d8e070338eb72078b81c0c83ab4a1e8e070310e9f317bb81c0c137d381c0be27eb81c0bc280381c0ba281b81c0b8283381c0b7284b81c0b5285b81c0b4287381c0b3288381c0b2289b81c0b128ab81c0b028c381c0af28d381c0ae28eb81c0ad28fb81c0ac291381c0ab292b81c0aa294b81c0aa297b81c0a929d381c0a82a3c4e26e07029ce9f178bb81c0a73aa46a34e070298eb11c8e381c0a63aec7a3ce070298ec32090381c0a53b248a44e070294ed12492381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12809 :=
  Segment.checked (readColumns 128 0x236e07026d365538d381c0994c948e34e070261304f38cb81c0974b934e30e0702552a4a38bb81c0944a120e2ae07024d2645389b81c0924910ce22e0702e572914890521ee0702e17090480fd21ae0702e1708f478f5214e0702dd6e8e470ed20ce07033198b75ba351a39581381c0c8600e0dfae070341803737c381c0d6608d4de0e07036d8a34372381963326a0c85bc32172381c031274381c031276381c031278381c030279b81c03027bb81c03127d381c03127f381c031280b81c032282381c032283b81c033285381c034286381c035287b81c037288b81c03828a381c03a28b381c03b28c381c03d28d381c03f28e381c04128f381c04328fb81c046290b81c048291381c04b290b81c04d28fb81c05028eb81c05428db81c05728cb81c05a28bb81c05e28ab81c062289381c066288381c06a286b81c06e285b81c073284b81c077283381c07c282381c081281381c086280381c08c27f381c09127e381c09727d381c09d27bb81c0a427ab81c0ab279b81c0b2278381c0bb276381c0c5272b81c0d42093c7465317194c486510f193c3064d0a192c20649061914146410418fc0c63b0318dc0c6310318ac1062505100000000000000000000000006e3205c0c61703185c4e07031c9c4e0703249c4e07032c9c4e0703389c0d317036440001d0e0175b81c0dc276b81c0d9277b81c0d62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨184,192,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13866 :=
  Segment.checked (readColumns 128 0x1f6e0703349f6e0703289f6e07031c9f6e0703149f8e0703089f8e0703009f8e0702f49f8e0702e89fae0702e09fae0702d89fae0702cc9fae0702c49fae0702bc9fae0702b09f8e0702a89f8e0702a09f8e0702989f6e0702909f6e0702889f4e0702809f2e0702789f0e0702749eee07026c9ece0702689e8e0702649e6e07025c9e4e0702589e0e0702549dce0702509dae07024c9d6e0702489d2e0702449cee0702449cae0702409c6e0702409c08f16f23c5b48f16ba3c5a68f16723c5908f160a4057491159a485e6e0703694e9737fb81c0d6284b81c0d2288381c0d028c381c0cd28f381c0ca292381c0c8294b81c0c6297b81c0c429a381c0c229c381c0c029eb81c0bf2a0b81c0bd2a2b81c0bc2a4b81c0bb2a6381c0bb2a8381c0ba2a9b81c0ba2ab381c0b92acb81c0ba2ae381c0ba2af381c0ba2b0b81c0bb2b1b81c0bb2b2b81c0bc2b3b81c0bd2b4b81c0bf2b5381c0c12b6381c0c22b6b81c0c42b7381c0c62b7b81c0c82b7b81c0ca2b8381c0cc2b8381c0ce2b8381c0d02b8381c0d22b8381c0d52b8381c0d72b8381c0d92b7b81c0dc2b7381c0de2b6b846d8e51b5ba86d4ee1b43cc6ccf91b23f86c5041afc286b91373b81c0d53ac46ddae070338ea72378b81c0c93a6cb5eae070318df0e07030c9f6e0703049fce0702fca02e0702f4a08e0702eca0ee0702e8a12e0702e4a18e0702e0a1ce0702d8a22e0702d4a26e0702d0a2ce0702cca32e0702c8a36e0702c0a3ce0702bca44e0702b4a4ce0702b0a54e0702a8a60e0702a4a74e07029ca88e070298a99168b381c0a43a8c6230e070290ead1b8db81c0a33ad4763ae070288ebd1f8fb81c0a13b0c8240e070280ecb2291381c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12725 :=
  Segment.checked (readColumns 128 0x90381c09c4e160e3ee07026d365538fb81c0994c948e3ce070261305038eb81c0974b934e36e0702552a4a38d381c0944a120e30e07024d264638b381c09249110e28e0702452242388b81c0b85c2412040487381c0b85c23d1e3e485b81c0b75ba391c3c483b81c0cc662dd6e8d468e9604e07031d863937eb81c0d0608e0deee0703598636377b81c0dc630d4d9a3416b0d05c033172b81c033274b81c032276b81c032278b81c03227ab81c03227cb81c03227e381c033280381c033281b81c034283381c035284b81c035286381c037287b81c038288b81c03928a381c03a28b381c03c28cb81c03e28db81c04028eb81c04128fb81c044290b81c046290b81c048291381c04b291381c04d290381c05028fb81c05328eb81c05728db81c05a28cb81c05d28b381c06128a381c065288b81c069287b81c06d286381c071285381c076283b81c07a282b81c07f281381c084280381c08927f381c08f27e381c09427d381c09a27c381c0a027b381c0a727a381c0ad278b81c0b5277381c0be275381c0c8271381c0d9200008e4586351418bc504000000000000000000000000000000001aeca16fb185c0c4171b81c0c4272381c0c5272381c0c6272381c0c8272381c0cb271b81c0cf271381c0d427036c41e0ea17a381c0de27b381c0db27c381c0d727cb81c0d327d381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨184,192,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13705 :=
  Segment.checked (readColumns 128 0x1e0e07034c9e2e0703409e2e0703349e4e07032c9e4e0703209e6e0703149e6e07030c9e8e0703009e8e0702f89eae0702ec9eae0702e49eae0702d89ece0702d09ece0702c89ece0702bc9ece0702b49ece0702ac9ece0702a49eae0702989eae0702949e8e07028c9e6e0702849e4e0702809e2e0702789e0e0702749dee07026c9dce0702689dae0702609d8e07025c9d4e0702589d2e0702549cee0702509cae07024c9c6e07024c9c09216fa445b89116ca445ac9116924059a901642405829015d24456891179b81c0da54a54dfee070358a12e070348a22e07033ca30e070330a3ce070328a48e07031ca54e070314a5ee070308a68e070300a72e0702f8a7ae0702f0a84e0702eca8ce0702e4a92e0702e0a9ae0702dcaa2e0702d8aa8e0702d4aaee0702d4ab4e0702d4abae0702d4ac0e0702d4ac4e0702d8acae0702d8acee0702dcad2e0702e4ad6e0702e8ad8e0702f0adce0702f8adee070300ae0e070308ae2e070310ae4e070318ae4e070320ae6e070328ae6e070330ae6e07033cae6e070344ae6e070350ae6e070358ae6e070360ae4e07036cae2e070378ae0e11b7b946dcea1b6bbc6d6f41b4be86ceff1b2c186c70e73381c0d53afc59d8e070334eb91d78381c0c83ac495e6e070310ea52d7b381c0c13a54ddf2e0702f8df8e0702f09fce0702e8a02e0702e4a08e0702dca0ee0702d8a12e0702d4a18e0702d0a1ce0702cca20e0702c8a26e0702c4a2ae0702c0a2ee0702bca32e0702b8a38e0702b4a3ee0702b0a42e0702b0a48e0702aca50e0702a8a60e0702a4a831088381c0a83a4c5228e0702a0e9f178bb81c0a73aa46a34e07029ceb31c8e381c0a63aec7a3ce070298ec32090381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13197 :=
  Segment.checked (readColumns 128 0x8db81c09e4f170e34e0702753a5938d381c09b4d958e32e070269345338c381c0984c140e2ee07025d2e4e38b381c0964b12ce28e0702552a49389b81c0ba5d24d2646488b81c0b95ca492444487381c0b95ca452242486381c0b85c2412040484b81c0b85c241203f482b81c0cc6630984b85c23d1e3d680b81c0cb5f8ecdf8e0703457e3a37b381c0d7610e4ddce0703718c373660d85aa361700d45c8e0700d09d0e0700d09d8e0700d09e0e0700d09e8e0700d09eee0700d09f6e0700d09fce0700d0a02e0700d4a08e0700d8a0ee0700d8a14e0700dca1ae0700e0a1ee0700e8a24e0700eca28e0700f4a2ee0700f8a32e070100a36e070108a3ae070110a3ee070118a42e070120a44e07012ca48e070134a46e070140a44e07014ca40e070158a3ce070164a38e070174a34e070184a2ee070190a28e0701a0a24e0701b0a1ee0701c0a18e0701d4a12e0701e4a0ee0701f8a08e07020ca04e0702209fee0702389fae07024c9f6e0702649f0e07027c9ece0702989e8e0702b49e2e0702d09dce0702f49d4e070320a592071381c0d9398c586611119843066108197c1465d021963fc656fe1953f0650fb193be864af9191be0642f81903dc63af718dbe0632f818b3e4626fa1883ec618fd10000000000000000000006eb2c5c0ca1703285c4e07032c9c4e0703389c4e0703449c0d517036c4001cce1175b81c0dd276b81c0d9277b81c0d62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨184,192,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13667 :=
  Segment.checked (readColumns 128 0x7c381c0ce27c381c0cb27c381c0c927c381c0c627cb81c0c427cb81c0c127cb81c0bf27cb81c0bc27cb81c0ba27cb81c0b727cb81c0b527cb81c0b327cb81c0b127cb81c0ae27cb81c0ac27c381c0aa27c381c0a827c381c0a627bb81c0a427b381c0a327ab81c0a127a381c09f279b81c09e279381c09d278b81c09b277b81c09a277381c099276381c098275b81c097274b81c096273b81c095273381c094272381c09427024c5be9316ea4c5b49316b24c5a693167a4c59493161a505789515aa5855a99179b81c0da280381c0d5284b81c0d2288b81c0cf28c381c0cd28fb81c0ca292b81c0c8295381c0c6298381c0c429ab81c0c329cb81c0c129f381c0c02a1381c0bf2a3381c0be2a5381c0bd2a7381c0bc2a8b81c0bc2aab81c0bb2ac381c0bb2adb81c0bb2aeb81c0bb2b0381c0bc2b1b81c0bc2b2b81c0bd2b3b81c0be2b4b81c0bf2b5b81c0c02b6381c0c22b7381c0c42b7b81c0c52b8381c0c72b8b81c0c92b8b81c0cb2b9381c0cd2b9381c0cf2b9381c0d12b9b81c0d32b9381c0d52b9381c0d72b9381c0da2b8b81c0dc2b83806e0e21b73986daeb1b63bc6d4f51b43e86ccff1b24146c30c1af451cee070354eb51c77381c0cd3ab495e4e070324ea12e7b381c0c53a14f9f2e070308df8e0703009fee0702f8a04e0702f0a0ae0702e8a10e0702e4a16e0702dca1ae0702d8a20e0702d4a24e0702d0a2ae0702cca2ee0702c4a34e0702c0a3ae0702bca40e0702b4a46e0702b0a4ee0702a8a56e0702a4a62e0702a0a74e070298a8ae070294a9b168b381c0a43a9c6632e07028ceaf1b8db81c0a23adc763ae070284ebf1f8fb81c0a13b1c8642e070280ecf2391b81c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 12748 :=
  Segment.checked (readColumns 128 0x240e07026d365638fb81c09a4d14ce3ee070261305038f381c0974b938e3ae0702592c4b38db81c0944a120e34e07024d264638c381c09249110e2ce070245224138a381c090480fce22e0702e1708f478f521ce0702dd6e8e470f1216e0702dd6e8d468e920ee07032d96b65b2311838581381c0c9600dcdfae070345803637bb81c0d6610d0ddee0703718a333660c85aa321700c45c8e0700c49d2e0700c09dae0700c09e2e0700c09e8e0700c09f0e0700c09f8e0700c49fee0700c4a04e0700c8a0ae0700c8a10e0700cca16e0700d0a1ce0700d8a20e0700dca26e0700e0a2ae0700e8a2ee0700f0a34e0700f4a38e0700fca3ae070108a3ee070110a3ee070118a3ee070124a3ee070130a3ce070138a38e070148a34e070154a30e070160a2ce070170a28e07017ca24e07018ca1ee07019ca1ae0701aca16e0701c0a12e0701d0a0ce0701e4a08e0701f8a04e07020ca00e0702209fce0702349f8e07024c9f4e0702649f2e07027c9eee0702989e8e0702b49e4e0702d09dee0702f49d6e07031c9c4e07036480000000000000000000000000000000000000001acca16f3145c0c4171381c0c4271b81c0c5272381c0c6272381c0c8272381c0cb271b81c0cf271381c0d327036c401e2e0179b81c0dc27ab81c0d827b381c0d427bb81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨184,192,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13496 :=
  Segment.checked (readColumns 128 0x1dae0703549dae0703489dce07033c9dce0703349dee0703289dee07031c9e0e0703149e0e0703089e2e0703009e2e0702f89e2e0702ec9e2e0702e49e4e0702d89e4e0702d09e4e0702c89e4e0702c09e4e0702b49e4e0702ac9e2e0702a49e2e07029c9e0e0702989dee0702909dce0702889dae0702849d8e0702809d6e0702789d4e0702749d2e0702709d0e0702689cce0702649cae0702609c6e07025c9c4e07025c9c09616ea585b69516c2545aa9516925059a94164a545869515e25456a9615725c5e6e070368a00e070354a12e070348a24e07033ca32e070330a3ee070328a4ae07031ca56e070314a60e07030ca6ae070304a74e0702fca7ee0702f8a86e0702f0a8ee0702eca96e0702e8a9ee0702e4aa4e0702e0aace0702dcab2e0702dcab8e0702dcabee0702dcac2e0702dcac8e0702e0acce0702e0ad2e0702e4ad6e0702e8adae0702f0adce0702f4ae0e0702fcae2e070304ae4e07030cae6e070314ae8e07031cae8e070324aeae07032caeae070334aeae070340aeae070348aeae070350aeae07035caeae070364ae8e070370ae6e070378ae4e21b8b986e0eb1b7bc06daf51b5bec6d5011b3c1c6cb0f73b81c0d53b145ddae070334ebd1f78b81c0c73ad499e8e07030ceab2e7bb81c0c03a6ce1f4e0702f8dfae0702eca00e0702e4a06e0702e0a0ae0702d8a10e0702d4a16e0702cca1ae0702c8a20e0702c4a24e0702c0a28e0702bca2ee0702b8a32e0702b4a36e0702b0a3ce0702aca40e0702a8a46e0702a8a4ce0702a4a52e0702a0a60e0702a0a831088381c0a73a5c562ae07029cea3188c381c0a63ab46e36e070298eb71d8eb81c0a53afc7e3ee070294ec72190b81c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12899 :=
  Segment.checked (readColumns 128 0x8db81c09d4e968e34e070271385738d381c09a4d150e32e070265325138c381c0974b938e2ee0702592c4b38b381c0954a924e28e0702512847389b81c0b95ca492444488b81c0b95ca452242487381c0b85c2412040486381c0b85c23d1e3e484b81c0cc662dd6e8e470f160ae0703117c3b380b81c0cc5e8e4df8e0703497c3837b381c0d7608d8ddee0703718a353660d05aa3316f8cc5c8e0700c89d0e0700c89d8e0700c49e0e0700c49e6e0700c49eee0700c89f4e0700c89fae0700c8a00e0700cca06e0700cca0ce0700d0a12e0700d4a18e0700d8a1ce0700e0a22e0700e4a26e0700e8a2ae0700f0a2ee0700f8a32e070100a36e070108a3ae070110a3ee070118a40e070124a42e07012ca42e070138a3ee070144a3ce070150a38e070160a32e07016ca2ee07017ca2ae07018ca24e07019ca20e0701aca1ae0701bca16e0701cca12e0701e0a0ce0701f4a08e070208a04e07021c9fee0702309fae0702489f6e0702609f2e0702789eee0702949eae0702b09e4e0702d09dee0702f09d6e07031c9c4e070364a4b22194c68653141954406530c19442464f0719341464b03191c086450119040063d0018e3fc634ff18bc0062b0018940461b0410000000000000000000000006eb2c5c0ca1703285c4e07032c9c4e0703349c4e0703409c0d517036c40001cce0175381c0dc276381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨176,192,224,256,81920,98304⟩ := (cutF 90112 (cutA 184 (cutB 240 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutF 86016 (cutB 240 b4_ok b5_ok) (cutB 240 b6_ok b7_ok))) (cutA 184 (cutF 94208 (cutB 240 b8_ok b9_ok) (cutB 240 b10_ok b11_ok)) (cutF 94208 (cutB 240 b12_ok b13_ok) (cutB 240 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
