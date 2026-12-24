import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
def b0 : Box := ⟨192,200,160,176,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14806 :=
  Segment.checked (readColumns 128 0x8db81c0c328db81c0bf28db81c0bc28db81c0b828db81c0b528db81c0b228db81c0af28db81c0ac28d381c0aa28d381c0a728cb81c0a528cb81c0a228c381c0a028bb81c09d28b381c09b28b381c09928ab81c097289b81c095289381c093288b81c092288381c090287381c08f286381c08d285381c08c284381c08b283381c08a282381c089281381c08827fb81c08827eb81c08727d381c08727bb81c08727ab81c087279381c087277b81c087276381c087274b81c087273381c088271b81c08826fa245b68a16aa2c59c8c16323457c8f15aa445e6e07036d509837eb81c0d7282b81c0d5286381c0d2289381c0d028c381c0ce28eb81c0cc291381c0cb293b81c0c9295b81c0c8297b81c0c7299b81c0c629bb81c0c629d381c0c629f381c0c52a0b81c0c62a2381c0c62a3b81c0c62a4b81c0c72a6381c0c82a7381c0c82a8381c0c92a9381c0ca2aa381c0cc2ab381c0cd2abb81c0ce2ac381c0d02acb81c0d12ad381c0d32ad381c0d42adb81c0d62adb81c0d72adb81c0d92ad381c0da2ad381c0dc2acb81c0dd2ac3806aee11ab3946aaea51a34aa6ee54a20aa2f357210a9cf958a04a9700599f8a8f075a9f0a870e5b1e8a79175b9e0a5f275b1d896c7515a1d056273175381c0d9559c8de0e0703594c7237a381c0d3509c8df0e0703453a7237e381c0cf4c9c8dfee0703352c73381b81c0cb491cce0ce0703251e74385381c0c7461d4e1ae0703151277388b81c0c2431e4e28e0702fd027d38c381c0bc28e381c0b9290381c0b5292381c0b0294b81c0ab297381c0a4299b81c09829c381c0b259210e7ae0702c562813a1381c0812a3b81c0812a6381c0812a8381c0812aa381c0822ac381c0842adb81c0862af381c0872b0b81c0892b2381c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13610 :=
  Segment.checked (readColumns 128 0x9a381c059299381c056298381c054296b81c051295b81c04f294b81c04d293381c04b291b81c049290381c04728eb81c04528cb81c04328b381c09148904e24e0702412040386b81c090480fce12e0702e1708f478f5206e0702dd6e8e470f11fae07033198b75ba391c3b57b381c0d6640e8ddae070375943a3680e45b639172381c038274b81c038277381c038279381c03827bb81c03927db81c03927fb81c03a281381c03a282b81c03b284381c03c285b81c03d286b81c03e288381c040289381c04128a381c04328ab81c04428bb81c04628c381c04828cb81c04a28d381c04c28d381c04f28db81c05128db81c05428d381c05628d381c05928c381c05c28b381c05f289b81c063288b81c066287381c06a286381c06e284b81c072283b81c076282381c07a281381c07e280381c08327eb81c08727db81c08c27d381c09127c381c09627b381c09b27ab81c0a0279b81c0a6279381c0ab278381c0b1277b81c0b7276b81c0be275b81c0c5274381c0cf2000000000000000000000000000000067b085b6ba1702d85cae0702d09d0e0702cc9d6e0702c89dce0702c89e0e0702c89e6e0702c89eae0702cc9eee0702d49f2e0702d89f8e0702e09fce0702eca02e0702f4a0ae070300a14e070310a1ce070320a24f97cb81c0cd38a3b5cee07034ce2eec70374a30e518cb81c0da28d381c0d428d381c0cf28db81c0cb28db81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨192,200,176,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14196 :=
  Segment.checked (readColumns 128 0x22ce070310a2ee070304a2ee0702f8a2ee0702e8a2ee0702dca2ee0702d0a2ee0702c4a2ee0702bca2ce0702b0a2ce0702a4a2ce07029ca2ae070290a2ae070288a28e07027ca28e070274a26e07026ca24e070264a22e07025ca20e070254a1ee07024ca1ce070244a18e070240a16e07023ca12e070234a0ee070230a0ae07022ca06e070228a02e0702249fee0702209fae07021c9f6e0702189f0e0702189ece0702189e6e0702149e0e0702149dae0702189d4e0702189cee0702189c8e0702189c08716e21c5ae881682245908a16022c5708d179b81c0db56a44dfae07035d3a9b383381c0d4286b81c0d2289b81c0cf28cb81c0cd28f381c0cb291b81c0c9294381c0c7296381c0c5298b81c0c429ab81c0c329c381c0c229e381c0c229fb81c0c12a1b81c0c12a3381c0c12a4b81c0c12a5b81c0c22a7381c0c22a8381c0c32a9b81c0c42aab81c0c52abb81c0c62acb81c0c72ad381c0c82adb81c0ca2ae381c0cc2aeb81c0cd2af381c0cf2af381c0d12afb81c0d22afb81c0d42afb81c0d62afb81c0d82af381c0d92af381c0db2aeb81c0dd2ae3806b6e11acb946b0ea1ab3bc6a8f41a8be469cff4e240a970650a28a8f0d52218a831552a10a73205320494a80175381c0d850200ddee0703513680379b81c0d24b200dece070341208237d381c0ce27eb81c0cc280381c0cb281b81c0c9283381c0c7284b81c0c5286381c0c3287b81c0c1289b81c0bf28b381c0bc28d381c0b928f381c0b6291381c0b3293b81c0af296381c0aa298b81c0a529bb81c09e29eb81c0972a1381c0912a3b81c08d2a6381c08b2a8b81c08b2aa381c08c2ac381c08c2adb81c08d2af381c08e2b0b81c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13309 :=
  Segment.checked (readColumns 128 0x98381c05c297381c059296381c056295381c054294381c051293381c04f291b81c04d290b81c04a28f381c04828db81c0944a11ce30e07024d264538a381c0924910ce22e0702452241386381c0b85c2412040484381c0b85c241203f481b81c0b85c23d1e3e47eb81c0cc662dd6e8e470f15ece0703598e3b376b81c0dd650ecda03a16d8e45c6e0700e49d2e0700e49dae0700e49e4e0700e49ece0700e49f4e0700e49fce0700e8a04e0700e8a0ae0700eca12e0700f0a18e0700f4a1ee0700f8a22e0700fca26e070104a2ae070108a2ee070110a32e070118a34e07011ca38e070124a3ae070130a3ce070138a3ce070140a3ee07014ca3ee070154a3ce070160a3ae07016ca36e070178a32e070188a2ce070194a28e0701a4a22e0701b0a1ce0701c0a16e0701d0a10e0701e0a0ce0701f4a06e070204a00e0702149fce0702289f8e07023c9f4e0702509f0e0702649ece07027c9e8e0702909e4e0702a89e2e0702c09dee0702d89dae0702f49d6e0703149cee07033880000000000000000000000000000000001acc216faf05c6e0702e89cce0702e09d2e0702dc9d6e0702dc9dce0702e09e0e0702e09e4e0702e89e6e0702ec9eae0702f49ece0702fc9f0e0703089f8e070314a08f279381c0c93853d5eaea75381c0ce486bbdcae070350e20ec70374a24e5189b81c0db28a381c0d528ab81c0d028ab81c0cc28b381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨192,200,160,176,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14698 :=
  Segment.checked (readColumns 128 0x230e07030ca30e070300a30e0702f4a2ee0702e4a2ee0702d8a2ee0702cca2ee0702c4a2ce0702b8a2ce0702aca2ae0702a4a2ae070298a28e070290a28e070284a26e07027ca24e070274a22e07026ca20e070264a1ee07025ca1ce070254a1ae070250a16e070248a12e070244a10e070240a0ce07023ca08e070238a04e070234a00e0702309fce07022c9f6e07022c9f0e0702289ece0702289e6e0702289e0e0702289dae0702289d6e0702289d0e07022c9cae07022c9c4e0702309bc8d16d2385aa8f167a4058e9215fa5056e9615626c5e6e0703689fce07035ca0ce070350a1ae070348a28e070340a32e070338a3ee070330a48e07032ca52e070328a5ae070324a62e070320a6ae070320a72e07031ca7ae07031ca80e07031ca86e07031ca8ce07031ca92e070320a98e070320a9ee070324aa2e070328aa6e07032caaae070330aaee070334ab2e070338ab6e070340ab8e070344abae070348abae070350abce070354abce07035cabce070360abce070364abce07036cabce070370abae070378abae01ae3893e8c2ad3994c862acba954822abbbd5c7f2aabd1627c2a9be9667a2a84016a782a6c196c762a4c396c742a1c596c7329e4816c7225a9c05666f1579bc5d6e070365546e378b81c0d5521b8deae0703493e6e37cb81c0d04d9bcdfae0703392e6f380b81c0cc499c0e08e0703291e71384381c0c8461c8e16e0703151073387381c0c3421d8e24e070304fc7b38ab81c0be28cb81c0bb28eb81c0b8290b81c0b4292b81c0b0294b81c0ac297381c0a7299b81c0a129cb81c09829f381c08c2a2381c0862a4b81c0852a6b81c0842a9381c0832ab381c0842ad381c0862aeb81c0872b0381c0882b2381c0892b3b81c08b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13631 :=
  Segment.checked (readColumns 128 0x266e070158a62e070150a5ee070144a5ae07013ca56e070130a50e070128a4ce070120a46e070118a40e070249244438eb81c09148908e34e070241204038b381c08f478f8e24e07023d1e3d387381c0b75ba391c3c484b81c0b75ba351a3a482381c0b75ba351a3947f381c0cb64b198cc160ad96c8c460e1deee0703598c37376b81c0dd648d8da03616d0d45c6e0700d49d0e0700d49dae0700d49e2e0700d49ece0700d49f4e0700d89fae0700d8a02e0700dca08e0700e0a0ee0700e4a14e0700e8a18e0700eca1ce0700f0a20e0700f8a24e0700fca26e070104a2ae07010ca2ce070114a2ee07011ca2ee070124a2ee070130a2ee070138a2ee070144a2ee07014ca2ce070158a28e070164a24e070170a20e070180a1ce07018ca16e07019ca12e0701aca0ee0701bca0ae0701cca06e0701dca02e0701f09fee0702009fae0702149f6e0702289f4e07023c9f0e0702509eee0702649eae0702789e8e0702909e6e0702a89e4e0702c09e2e0702d89dee0702f49dae0703109d2e070338800000000000000000000000000000001aabd16f2e05c6e0702d49cce0702cc9d2e0702c89d8e0702c89dee0702c89e2e0702c89e6e0702cc9eae0702d09eee0702d89f2e0702e09f6e0702e89fae0702f4a00e070300a0ae070310a14e070320a1cf77bb81c0cd388bbdcce07034ce26ec70374a2ae518ab81c0db28b381c0d528bb81c0d028bb81c0cb28c381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨192,200,176,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14092 :=
  Segment.checked (readColumns 128 0x226e070314a26e070308a26e0702f8a26e0702eca26e0702e0a26e0702d4a26e0702cca24e0702c0a24e0702b4a24e0702aca22e0702a0a22e070298a20e07028ca20e070284a1ee07027ca1ce070274a1ce07026ca1ae070264a18e07025ca16e070254a12e070250a10e070248a0ce070244a08e070240a06e07023ca02e0702389fee0702349fae0702309f6e07022c9f2e0702289ece0702289e8e0702249e2e0702249dce0702249d8e0702249d2e0702249cce0702289c6e0702289c08b16e22c5ae8c168a345948e16123c57491158a505e8e0703689fce07035ca0ee070350a1ce070344a28e07033ca34e070334a40e07032ca4ae070324a54e070320a5ce07031ca66e070318a6ee070314a76e070310a7ce07030ca84e07030ca8ae07030ca90e07030ca96e07030ca9ce070310aa2e070310aa6e070314aace070318ab0e07031cab4e070320ab8e070324abae070328abee070330ac0e070334ac2e07033cac2e070340ac4e070348ac4e07034cac4e070354ac4e07035cac4e070360ac4e070368ac2e070370ac2e070374ac0e01afb886bae71ae3ac6b4f01ac3d5368d2ab3e940882a9c0146842a841d4a812a64394c7f2a3c554c7d2a04794c7b2529e85d4e07035d407a378381c0d34d1ecde8e0703412a7b37c381c0ce481f4df6e070331128037f381c0cb280b81c0c9282381c0c7283b81c0c5285381c0c4286b81c0c2288b81c0bf28a381c0bd28bb81c0bb28db81c0b828fb81c0b5291b81c0b2293b81c0ae296381c0aa299381c0a629c381c0a129f381c09c2a1b81c0972a4b81c0932a7381c08f2a9b81c08e2ab381c08e2ad381c08e2aeb81c08f2b0b81c08f2b2381c0902) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13326 :=
  Segment.checked (readColumns 128 0x25ee070164a5ae070158a58e070150a54e070144a50e070138a4ce070130a46e0702552a4a390b81c0944a120e3ce07024d264538db81c09249110e30e070245224238ab81c09048100e22e07023d1e3e386b81c0b85c23d1e3d484381c0b75ba391c3c481b81c0cc662dd6e8d468e95fae0703398c3937b381c0d7630e0ddae07037592373678dc5b436171b81c036274381c036276b81c036278b81c03627ab81c03627cb81c03627eb81c036280b81c037282381c038284381c038285b81c039286b81c03b288381c03c289381c03d28a381c03f28ab81c04028bb81c04228c381c04428cb81c04628d381c04828db81c04b28db81c04d28db81c05028db81c05228d381c05528cb81c05828bb81c05b28ab81c05f289381c062288381c066286b81c069285b81c06d284381c071283381c076282381c07a281381c07e27fb81c08327eb81c08827e381c08d27d381c09227c381c09727b381c09d27ab81c0a2279b81c0a8279381c0ae278381c0b5277381c0bc276381c0c4274381c0cd2000000000000000000000000000000000067b185b6be1702e85c8e0702e09cee0702dc9d4e0702dc9d8e0702dc9dce0702e09e0e0702e49e4e0702ec9e6e0702f49e8e0702fc9eae0703089ece0703149f8e070324a0af276b81c0cd3853c5cae07034ce1aed70374a1ee6188381c0dc288381c0d6288b81c0d1289381c0cd289381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨200,208,160,176,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14761 :=
  Segment.checked (readColumns 128 0x8d381c0c528d381c0c228d381c0be28d381c0bb28d381c0b728d381c0b428d381c0b128d381c0ae28cb81c0ac28cb81c0a928cb81c0a628c381c0a428c381c0a128bb81c09f28b381c09d28ab81c09a28ab81c09828a381c096289b81c094288b81c092288381c091287b81c08f286b81c08e285b81c08c284b81c08b284381c08a283381c089282381c088280b81c08727fb81c08727e381c08627d381c08627bb81c08527a381c085278b81c085277381c085275b81c086274381c086272b81c086271381c08726fa205b48816a22459a8a16222c57a8d172b81669027ab81c0da53a58dfee07035ca0ee070350a1ce070344a28e07033ca32e070334a3ee07032ca48e070328a50e070320a58e07031ca62e070318a68e070314a70e070314a78e070310a7ee070310a84e070310a8ae070310a90e070314a96e070314a9ae070318aa0e07031caa4e070320aa8e070324aace070328aaee07032cab2e070334ab4e070338ab6e070340ab8e070348ab8e07034cabae070354abae070358abae070360abae070364ab8e07036cab8e070370ab6e070378ab4e01acb886aee71ab3ad468c2aa3c152872a93d55a832a7bed60802a6409647e2a4425667b2a1c41687929ec6968782599d8564751579d05d6e0703615274378381c0d5521ccde8e07034d407337c381c0d14e1ccdf8e07033d307437fb81c0cd4a1d0e04e07032d2275382b81c0c9471d8e12e07031d1677386381c0c5441e0e1ee070309087b389b81c0bf28bb81c0bc28d381c0b928f381c0b5291381c0b0293b81c0ab296381c0a4298b81c09929b381c0b259210e76e0702c562823a0b81c0812a3381c0812a5b81c0812a7b81c0812a9b81c0832abb81c0842ad381c0862aeb81c0872b0381c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13575 :=
  Segment.checked (readColumns 128 0x9ab81c05d299b81c05a298b81c057297b81c055296b81c052295381c050294381c04e292b81c04b291381c04928fb81c04728e381c09349918e32e070249244438ab81c09148908e22e0702452241386b81c0b85c241203f484381c0b85c23d1e3e481381c0cc662e1708f478f55f8e070339923c37ab81c0d8638ecdd6e070379943a3690e85bc39172381c039274b81c039277381c039279b81c03927bb81c03927db81c03a27fb81c03a281381c03b282b81c03c284381c03c285b81c03e287381c03f288381c040289381c04228a381c04328b381c04528bb81c04728cb81c04928d381c04b28d381c04d28db81c04f28db81c05228db81c05428db81c05728d381c05a28cb81c05d28bb81c06028a381c063289381c067287b81c06a286b81c06e285381c072283b81c076282b81c07a281381c07f280381c08327f381c08827e381c08c27d381c09127c381c09627b381c09b27a381c0a1279b81c0a6278b81c0ac278381c0b2277381c0b8276b81c0bf275b81c0c7273b81c0d120000000000000000000000000000000068b105babc171381c0b9273381c0b6274b81c0b5276381c0b5277b81c0b5278b81c0b5279b81c0b627b381c0b727c381c0b827d381c0ba27e381c0bd27fb81c0bf282381c0c2284b81c0c6286b81c0ca288be1f0e07033ce26ec72b81c0d538aba862ee018c381c0d828c381c0d328cb81c0ce28d381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨200,208,176,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14154 :=
  Segment.checked (readColumns 128 0x8a381c0c728ab81c0c328ab81c0c028ab81c0bd28ab81c0b928ab81c0b628ab81c0b328ab81c0b128ab81c0ae28ab81c0ab28ab81c0a828a381c0a628a381c0a328a381c0a1289b81c09f289381c09c289381c09a288b81c098288381c096287b81c094287381c092286b81c091285b81c08f285381c08e284381c08c283381c08b282381c08a281381c089280381c08827f381c08727e381c08627d381c08527c381c08527ab81c084279381c084277b81c084276381c084274b81c084273381c085271b81c0852702145b68616b21c59e8716322057e89172b816c8b27b381c0da5623cdfee0703593c98383b81c0d3287381c0d128ab81c0ce28d381c0cc290381c0ca292b81c0c8294b81c0c6297381c0c4299381c0c329b381c0c229d381c0c129eb81c0c02a0b81c0c02a2381c0c02a3b81c0c02a5381c0c02a6b81c0c02a7b81c0c12a9381c0c12aa381c0c22ab381c0c32ac381c0c42ad381c0c52ae381c0c72aeb81c0c92af381c0ca2afb81c0cc2b0381c0ce2b0381c0cf2b0381c0d12b0b81c0d32b0b81c0d52b0381c0d62b0381c0d82b0381c0da2afb81c0dc2af381c0dd2aeb806b8e31ad39c6b2ec1abbc46a8f61a93f069f024d240a97094fa28a8f1050a1ca831851a10a6f25512089d4e07035d3a82377b81c0d34c20cde6e070345248437b381c0cf27cb81c0cd27e381c0cc27fb81c0ca281381c0c9282b81c0c7284381c0c5285b81c0c3287381c0c1288b81c0bf28a381c0bc28c381c0b928e381c0b6290381c0b3292381c0af294b81c0aa297381c0a529a381c09f29db81c0982a0381c0922a3381c08e2a5b81c08b2a7b81c08c2a9b81c08c2abb81c08d2ad381c08d2aeb81c08e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13276 :=
  Segment.checked (readColumns 128 0x98381c060297b81c05d296b81c05a295b81c057294b81c055293b81c052292b81c050291b81c04e290381c0964b12ce3ae0702552a4938d381c0944a11ce2ee07024d264638a381c09249110e20e0702452242386381c0b95ca452241483b81c0b85c2412040481381c0cc662e1708f478f95f8e0703418e3d37a381c0d8638f0dd4e070379943b3690ec5ba3a172381c03a274b81c03a277381c03a279381c03a27b381c03a27d381c03a27f381c03a281381c03b282b81c03c284b81c03c286381c03d287b81c03e288b81c04028a381c04128b381c04328c381c04428cb81c04628db81c04828e381c04a28eb81c04c28f381c04e28fb81c05128fb81c05328fb81c05628fb81c05928f381c05c28e381c05f28d381c06228bb81c06528a381c069289381c06d287b81c071286381c075284b81c079283381c07d281b81c081280b81c08627f381c08b27e381c09027d381c09527c381c09a27b381c09f27a381c0a5279381c0ab278381c0b1277381c0b7276381c0be275381c0c6273381c0d02000000000000000000000000000000000006c3105c0bf172381c0bc273b81c0bb274b81c0ba276381c0ba277381c0bb278381c0bc279381c0bd279b81c0bf27ab81c0c127bb81c0c427db81c0c7281b81c0cb284bd1e8e07033ce18ee72381c0d5387ba8622e0188b81c0d9289381c0d4289b81c0cf28a381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨200,208,160,176,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14670 :=
  Segment.checked (readColumns 128 0x22ce070318a2ce070308a2ce0702fca2ce0702f0a2ce0702e0a2ce0702d4a2ce0702c8a2ae0702c0a2ae0702b4a2ae0702a8a28e0702a0a28e070294a26e07028ca26e070280a24e070278a22e070270a20e070268a1ee070260a1ce070258a1ae070250a18e07024ca14e070244a12e070240a0ee07023ca0ae070238a06e070234a02e0702309fee07022c9fae0702289f6e0702249f0e0702249eae0702249e6e0702249e0e0702249dae0702249d4e0702249cee0702249c8e0702289c08a16f22c5b28c16a23459c8e16324057c9115ba4c5cce0552649ece070364a00e070358a10e07034ca1ee070344a2ae07033ca36e070334a40e070330a4ae070328a54e070324a5ce070320a66e07031ca6ee070318a76e070318a7ce070318a84e070318a8ae070318a90e070318a96e070318a9ce07031caa0e070320aa6e070324aaae070324aaee070328ab2e070330ab6e070334ab8e070338abae070340abce070344abee07034cac0e070350ac0e070354ac0e07035cac0e070360ac0e070368ac0e07036cac0e070374abee070378abce01aeb8d408a2ae3a14c852ad3b154812ac3c55a7e2ab3d9607c2aa3f164792a8c0966772a6c2568762a4c4168742a2461687329dc8d66712589c055a70176381c0d7541bcde2e070351466f37b381c0d14f1bcdf2e07033d347037eb81c0cd4b1c0e00e07032d2471381b81c0c9471c8e0ee07031d1673385381c0c5439d4e1ae07030d0677388b81c0c028a381c0be28bb81c0bb28db81c0b828fb81c0b4291b81c0b0293b81c0ac296381c0a7298b81c0a129b381c09829e381c08c2a1381c0862a3b81c0842a6381c0832a8b81c0832aab81c0842acb81c0862ae381c0872afb81c0882b1b81c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13608 :=
  Segment.checked (readColumns 128 0x26ae070168a66e070160a62e070154a5ee070148a5ae070140a54e070134a50e07012ca4ae0702552a49391381c0944a11ce40e07024d264538e381c0924910ce32e070245224138ab81c090480fce22e07023d1e3e386b81c0b75ba391c3c484381c0b75ba391c3b481b81c0cc662dd6e8d468e95f8e0703418a3937ab81c0d8628e0dd6e07037992373688d85b836172381c036274b81c036276b81c036279381c03627b381c03627d381c03627f381c037280b81c037282381c038283b81c039285381c03a286381c03b287b81c03d288b81c03e289381c04028a381c04228ab81c04328b381c04528bb81c04728c381c04a28c381c04c28c381c04e28c381c05128c381c05428bb81c05728ab81c05a289b81c05d288b81c060287381c064286381c067285381c06b283b81c06f282b81c073281b81c078280b81c07c27fb81c08127eb81c08527db81c08a27d381c08f27c381c09427bb81c09927ab81c09f27a381c0a5279b81c0aa278b81c0b1278381c0b7277381c0be276381c0c6274381c0d020000000000000000000000000000000006bafc5c0ba172381c0b7273b81c0b6275381c0b5276b81c0b5277b81c0b5278b81c0b627a381c0b727b381c0b827c381c0ba27cb81c0bc27e381c0bf27fb81c0c2282381c0c5284b81c0c9286bd9ece070338e20ed72b81c0d53893a8628e018a381c0d928ab81c0d328ab81c0ce28b381c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨200,208,176,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 14056 :=
  Segment.checked (readColumns 128 0x88b81c0c8288b81c0c4288b81c0c1288b81c0be288b81c0ba288b81c0b7288b81c0b5288b81c0b2288b81c0af288b81c0ac288381c0aa288381c0a7288381c0a5287b81c0a3287b81c0a0287381c09e286b81c09c286b81c09a286381c098285b81c096285381c094284381c093283b81c091282b81c090281b81c08f281381c08e280381c08d27f381c08c27e381c08b27d381c08a27c381c08927b381c089279b81c088278b81c088277381c088275b81c088274381c088272b81c088271381c08926fa245b68a16b2285a08b164a305828d15ca3c5cce057a489ece070364a00e070358a10e07034ca20e070344a2ce070338a38e070330a42e070328a4ce070324a56e07031ca60e070318a68e070310a70e070310a78e07030ca80e070308a86e070308a8ee070308a94e070308a9ae070308aa0e070308aa4e07030caaae07030caaee070310ab2e070314ab6e070318abae07031cabee070324ac0e070328ac2e070330ac4e070334ac6e07033cac8e070344ac8e070348ac8e070350ac8e070354ac8e07035cac8e070364ac6e070368ac6e070370ac4e070378ac2e01b03906bce91aebb46b6f21acbdd348c2ab3f53e872a9c0d42842a842546812a6441487f2a3c61487d2a0489447c275b81c0d64e9f0de0e070349307c37a381c0d0499f4deee0703391a7f37db81c0cc27f381c0ca280381c0c8281b81c0c7283381c0c5284b81c0c3286381c0c1287b81c0bf289381c0bd28b381c0ba28cb81c0b828eb81c0b5290381c0b2292b81c0ae294b81c0aa297b81c0a629ab81c0a129db81c09c2a0b81c0972a3b81c0932a6381c08f2a8b81c08f2aab81c08e2acb81c08f2ae381c08f2b0381c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13314 :=
  Segment.checked (readColumns 128 0x260e070174a5ce070168a5ae07015ca56e070154a52e070148a4ee07013ca4ae07025d2e4d391b81c0964b12ce40e0702552a4938eb81c09349918e36e070249244438bb81c0924910ce28e0702452241388381c0b85c241203f486381c0b85c23d1e3e483b81c0b75ba391c3c481381c0cc662dd6e8e470ed5f8e070345883a37ab81c0d8628e4dd6e07037992383688dc5b837171b81c037274381c036276b81c036278b81c03627ab81c03627cb81c03727eb81c037280381c038282381c038283b81c039285b81c03a286b81c03b288381c03c289381c03e28a381c03f28b381c04128bb81c04328cb81c04528d381c04728db81c04928db81c04b28e381c04e28e381c05028e381c05328db81c05628cb81c05928bb81c05c28ab81c05f289b81c063288381c066287381c06a285b81c06e284b81c072283381c076282381c07a281381c07f280381c08427f381c08827e381c08d27d381c09327c381c09827b381c09d27ab81c0a3279b81c0a9278b81c0af278381c0b6277381c0bd275b81c0c5273b81c0d020000000000000000000000000000000000068b205bac0171381c0bd272b81c0bb274381c0ba275381c0ba276b81c0bb277381c0bc278381c0bd279381c0bf279b81c0c127a381c0c427ab81c0c727eb81c0cb282bc9e4ed76ba5d2e07033d612ef72381c0d53863ac61ae2187381c0da287b81c0d4288381c0d0288381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨192,200,160,176,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 14599 :=
  Segment.checked (readColumns 128 0x228e070310a28e070304a28e0702f8a28e0702e8a26e0702dca26e0702d4a26e0702c8a24e0702bca24e0702b4a22e0702a8a22e0702a0a20e070294a1ee07028ca1ce070284a1ce07027ca1ae070274a18e07026ca16e070268a12e070260a10e070258a0ee070254a0ae070250a06e07024ca02e0702489fee0702449fae0702409f6e07023c9f2e0702389ece0702389e8e0702389e2e0702389dce0702389d8e0702389d2e0702389cce07023c9c6e07023c9c09016e2445b09216a24c59c95163a5c57e9a15aa74401e8e0703649fee070358a0ee07034ca1ce070344a2ae07033ca36e070338a40e070330a4ce07032ca54e070328a5ee070324a66e070324a6ee070320a76e070320a7ee070320a86e070320a8ce070320a92e070324a98e070324a9ee070328aa4e070328aa8e07032caace070330ab0e070334ab4e070338ab8e07033cabce070344abee070348ac0e07034cac2e070354ac2e070358ac4e07035cac4e070364ac4e070368ac4e07036cac4e070374ac2e070379388a3b0b8146842b038d4e802afb9d567d2aebad5c7a2ae3c162782ad3d566762abbe96a742aac016c722a94196c712a74356c6f2a4c556c6e2a1c756a6d29c4ad666c2589ac55c6b175b81c0d8541acde4e070351466b37b381c0d14f1acdf4e070339326b37f381c0cc4a1b0e04e070329206d382b81c0c8461b8e12e070319106f386381c0c4421c8e20e070304fe75389b81c0bf28b381c0bc28d381c0ba28f381c0b7291381c0b3293381c0b0295381c0ac297b81c0a829a381c0a329cb81c09d29fb81c0972a2b81c0902a5381c08b2a7b81c0882aa381c0872ac381c0872ae381c0882afb81c0892b1b81c08a2b3381c08b2b4b81c08c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13673 :=
  Segment.checked (readColumns 128 0x266e070150a62e070144a5ee07013ca5ae070130a56e070128a50e07011ca4ce07024d2645391b81c0924910ce40e070245224138eb81c090480fce34e07023d1e3d38b381c08e470ece24e0702351a3a387381c0b65b2311838484b81c0b65b2311837482381c0cb65ad96c8b458d95fce0703398a3537bb81c0d6628d0ddae07037590333678cc5b232171381c032273b81c032276381c032278381c03227ab81c03227cb81c03227e381c033280381c034281b81c034283381c035284381c036285b81c038286b81c039287b81c03b288381c03c289381c03e289b81c04028a381c04228a381c04428ab81c04628ab81c04828ab81c04b28a381c04d28a381c050289b81c053288b81c056287b81c059286b81c05d285b81c060284b81c064283b81c068282b81c06c281b81c070280b81c075280381c07927f381c07e27eb81c08227db81c08727d381c08c27cb81c09227c381c09727bb81c09c27b381c0a227ab81c0a8279b81c0ae279381c0b5278381c0bc277381c0c3275381c0cd200000000000000000000000000000000673085b4b91702d85c8e0702d09cee0702c89d4e0702c89dae0702c89dee0702c89e2e0702cc9e6e0702d09eae0702d89eee0702e09f0e0702e89f4e0702f49f6e0703009fee07030ca0ce07031ca14f57ab81c0cc3873c1cae07034ce20ed70374a24e6189381c0db289b81c0d5289b81c0d028a381c0cc28a381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨192,200,176,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 14020 :=
  Segment.checked (readColumns 128 0x21ee070318a1ee07030ca1ee070300a1ee0702f4a1ee0702e8a1ee0702dca1ce0702d0a1ce0702c4a1ce0702bca1ae0702b0a1ae0702a8a1ae0702a0a18e070294a16e07028ca16e070284a14e07027ca12e070274a10e07026ca0ee070268a0ce070260a0ae070258a06e070254a02e070250a00e07024c9fce0702489f8e0702449f4e0702409f0e07023c9ece0702389e8e0702389e4e0702349dee0702349dae0702349d4e0702349cee0702349c8e0702349c08e16f23c5b48f16b2405a29216524c5849515d25c5649a107a381c0da27fb81c0d6284381c0d3287b81c0d128b381c0cf28e381c0cd290b81c0cb293b81c0ca296381c0c9298381c0c729ab81c0c629cb81c0c629eb81c0c52a0b81c0c52a2381c0c52a4381c0c52a5b81c0c52a7381c0c52a8b81c0c52aa381c0c62ab381c0c72acb81c0c72adb81c0c82aeb81c0c92afb81c0ca2b0381c0cb2b1381c0cd2b1b81c0ce2b2381c0d02b2b81c0d12b2b81c0d32b3381c0d42b3381c0d62b3381c0d72b3381c0d92b3381c0da2b2b81c0dc2b2381c0de2b23806c6e41b0ba06c0ec4da24abcf150210ab8f651a04ab4fb529f8aaf01531f0aa907539e8aa30e539e4a9915539dca8d1e531d8a7b29521d49d6e07035d3e75378b81c0d24d1d8deae07033d287737cb81c0cd479e0df8e07032d127b37fb81c0c9281b81c0c7283381c0c5284b81c0c3286381c0c2287b81c0c0289381c0bd28ab81c0bb28cb81c0b928e381c0b6290381c0b4292381c0b1294381c0ad296b81c0aa299381c0a629c381c0a229f381c09e2a2381c09a2a5381c0962a8381c0932aab81c0912ac381c0912ae381c0902b0381c0902b1b81c0912b3381c0912) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13351 :=
  Segment.checked (readColumns 128 0x25ce07015ca5ae070150a56e070144a52e070138a4ee0702592c4c392b81c0954a924e46e0702512847390b81c09349914e3ce070249244338db81c09148904e30e070241203f38ab81c08f478f4e22e0702dd6e8e470ed21ae0702dd6e8d468e9210e0702d96c8c460e1206e07032d96b65b231183757eb81c0cf618d8dece07035d8835376b81c0dd638d0d9c3316c8cc5c4e0700cc9cee0700c89d8e0700c89e0e0700c89e8e0700c89f0e0700cc9f8e0700cc9fee0700d0a06e0700d0a0ce0700d4a12e0700d8a18e0700dca1ce0700e4a20e0700e8a24e0700f0a28e0700f4a2ae0700fca2ce070104a2ee07010ca30e070114a30e070120a30e070128a30e070130a30e07013ca2ee070148a2ae070154a26e070160a22e070170a1ee07017ca1ae07018ca16e07019ca12e0701aca0ee0701bca0ae0701cca06e0701e0a02e0701f09fee0702049fae0702189f8e07022c9f4e0702409f2e0702549eee07026c9ece0702849eae07029c9e6e0702b49e4e0702cc9e0e0702ec9dae07030c9d2e070334800000000000000000000000000000000001aebf16faec5c6e0702e49cce0702e09d0e0702dc9d6e0702dc9dae0702e09dee0702e49e0e0702e89e2e0702f09e4e0702fc9e6e0703049e4e0703149e0e0703209fef875b81c0cd3833cdc8e07034ce14ee70374a18e6186381c0dc286b81c0d6287381c0d2287381c0cd287b81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨192,200,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 12987 :=
  Segment.checked (readColumns 128 0x85b81c0c7285b81c0c4285381c0c1285381c0be285381c0bb285381c0b9284b81c0b6284b81c0b3284b81c0b1284381c0af284381c0ac283b81c0aa283381c0a8283381c0a6282b81c0a4282381c0a2281b81c0a0281b81c09e281381c09c280381c09b27fb81c09a27eb81c09827e381c09727d381c09627c381c09527bb81c09427ab81c094279b81c093278b81c092277381c092276381c092274b81c092273381c092271b81c0932702505ba9516ca585aa97168a645969b162278576a2100007a381c0d927fb81c0d6284381c0d3287b81c0d128ab81c0d028db81c0cf290b81c0ce293381c0cd295b81c0cc298381c0cc29a381c0cb29c381c0cb29e381c0cb2a0381c0cc2a2381c0cc2a3b81c0cc2a5381c0cd2a7381c0cd2a8b81c0ce2a9b81c0cf2ab381c0d02acb81c0d02adb81c0d12aeb81c0d22afb81c0d32b0b81c0d42b1381c0d62b1b81c0d72b2381c0d82b2b81c0d92b2b81c0da2b2b81c0db2b3381c0dc2b3381c0dd2b2b81c0de2b2b806c8e01b1b906c4e81b0bb12e882afbc53a822af3d9427f2ae3ed487c2acc054a7a2ab41d4e782a9c394e762a745550752a4c754e732a0c9d4c722529c454471175b81c0d74d9c8de2e07034d287437ab81c0d0469d8df2e070339087b37e381c0cc27fb81c0ca281381c0c8282b81c0c6284381c0c4285b81c0c2287381c0c1288b81c0be28a381c0bc28bb81c0ba28db81c0b828f381c0b5291381c0b2293381c0b0295381c0ad297b81c0a929ab81c0a629e381c0a32a1b81c09f2a5381c09c2a8381c0992ab381c0972ad381c0962af381c0952b1381c0952b2b81c0942b4b81c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13042 :=
  Segment.checked (readColumns 128 0x256e070150a54e070144a50e07013ca4ee0702592c4c392b81c0954a924e46e0702512847390b81c09249110e3ee070245224238eb81c09048100e34e07023d1e3e38bb81c08e470f0e28e0702351a3a388381c0b75ba351a39486381c0b65b2311837484381c0cb65ad96c8b458d9606e070321843437eb81c0d1600ccdece07035d8432376b81c0dd630c4d9a3016c0c05c030173381c02f275381c02f277b81c02f279b81c02f27bb81c03027d381c03027f381c031280b81c031282381c032283381c033284381c035285381c036286381c037286b81c039287381c03b287b81c03d287b81c03f287b81c041287b81c043287b81c045287b81c048287381c04a286b81c04d286381c050285b81c053284b81c057283b81c05a282b81c05e282381c062281381c066280b81c06a27fb81c06f27f381c07327eb81c07827db81c07d27d381c08227cb81c08727c381c08c27bb81c09127b381c09727b381c09c27ab81c0a227a381c0a8279b81c0ae279381c0b5278381c0bb277381c0c3275381c0cd200000000000000000000000000000000000683185b6be1702ec5c6e0702e49cce0702e49cee0702e49d2e0702e49d6e0702e89d8e0702f09dae0702f49dae0703009dae0703089dae0703149d6e0703249d0e0703389c8e070350a0cf070374a10e7184b81c0dd284b81c0d7285381c0d3285381c0cf285b81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨200,208,160,176,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 14584 :=
  Segment.checked (readColumns 128 0x226e07031ca26e07030ca24e070300a24e0702f0a24e0702e4a24e0702d8a24e0702d0a22e0702c4a22e0702b8a22e0702b0a20e0702a4a20e07029ca1ee070290a1ce070288a1ce070280a1ae070278a18e070270a16e070268a14e070260a12e07025ca0ee070254a0ce070250a08e07024ca04e070244a00e0702409fce07023c9f8e07023c9f4e0702389f0e0702349ece0702349e6e0702309e2e0702309dce0702309d6e0702309d0e0702309cce0702349c6e0702349c08e16e23c5b090169a4459a9316325457c9715aa68556a01733805eee070364a02e070354a12e07034ca20e070340a2ee07033ca38e070334a44e070330a4ee070328a58e070324a60e070320a6ae070320a72e07031ca7ae07031ca82e07031ca88e07031ca8ee07031ca96e07031ca9ce070320aa0e070320aa6e070324aace070328ab0e07032cab4e070330ab8e070334abce070338abee07033cac2e070344ac4e070348ac6e07034cac6e070354ac8e070358ac8e07035cac8e070364ac8e070368ac8e070370ac6e070374ac6e04ea1cac4e051a0cac2e4539fcac0e9559f0abced571e4abaf2581dcab6f7591d4ab0fc599ccaad025a1c8aa5095a1c0a9f0f5a1bca9517599b8a8720591b4a6932581b09586b176b81c0d7531acde4e07034d426b37b381c0d04e1b0df4e070339306c37f381c0cc4a1b4e02e0703291e6d382b81c0c8459bce10e0703190e70385b81c0c3419c8e1ce070304fa77389381c0bf28ab81c0bc28c381c0b928e381c0b6290381c0b3292381c0b0294381c0ac296381c0a8298b81c0a329bb81c09d29eb81c0962a1b81c08f2a4381c08a2a7381c0882a9b81c0862abb81c0872adb81c0882af381c0892b1381c08a2b2b81c08b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13643 :=
  Segment.checked (readColumns 128 0x268e070160a64e070154a60e070148a5ce070140a58e070134a54e0702592c4b394381c0944a120e4ae07024d2646391381c09249110e40e070245224238e381c09048100e32e07023d1e3e38ab81c08e470f0e24e0702dd6e8e470ed21ae0702dd6e8d468e5210e0702d96c8c460e1206e07032d96b65b231183757eb81c0d1618d8deae0703618835375b81c0de640d0da03316d8cc5c6e0700cc9d0e0700c89d8e0700c89e2e0700c89eae0700cc9f2e0700cc9f8e0700cca00e0700d0a06e0700d4a0ce0700d8a10e0700dca16e0700e0a1ae0700e8a1ee0700eca22e0700f4a24e0700f8a26e070100a28e070108a2ae070110a2ae070118a2ae070124a2ae07012ca2ae070138a28e070144a26e070150a22e07015ca20e070168a1ce070174a16e070184a12e070194a0ee0701a4a0ae0701b4a08e0701c4a04e0701d4a00e0701e49fce0701f89fae07020c9f6e0702209f4e0702349f2e0702489eee07025c9ece0702749eae07028c9e8e0702a49e6e0702bc9e2e0702d89e0e0702f49dae0703149d2e07033c8000000000000000000000000000000001a0c416daf05c0b8172b81c0b6274381c0b5275b81c0b5276b81c0b5278381c0b6279381c0b727a381c0b827ab81c0ba27bb81c0bc27cb81c0bf27db81c0c227fb81c0c5282b81c0c92853d5eae070338e1aef72381c0d5387bac622e1188b81c0d9289381c0d3289381c0cf289b81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨200,208,176,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13971 :=
  Segment.checked (readColumns 128 0x21ae070320a1ae070314a1ae070308a1ae0702f8a1ae0702eca1ae0702e4a1ae0702d8a1ae0702cca1ae0702c0a1ae0702b8a18e0702aca18e0702a4a16e07029ca16e070290a14e070288a14e070280a12e070278a10e070270a0ee070268a0ce070260a0ae07025ca08e070254a04e070250a00e07024c9fee0702489fae0702449f6e0702409f2e07023c9eee0702389eae0702349e6e0702349e2e0702309dee0702309d8e07022c9d2e07022c9cee0702309c8e0702309c08c16ea345b28e16aa3c5a090164a445829315ca54562971733805eee070364a02e070354a14e070348a22e070340a2ee070338a3ae070330a46e070328a50e070324a5ae070320a64e070318a6ce070318a74e070314a7ce070310a84e070310a8ce07030ca92e07030ca98e07030ca9ee070310aa4e070310aaae070314ab0e070314ab4e070318ab8e07031cabce070320ac0e070324ac4e070328ac6e070330ac8e070334acce070338acce070340acee070348acee07034cad0e070354ad0e070358ad0e070360ad0e070364acee07036cacee070374acce01b2b846c8e61b13a86c2ef4da20abef34fa0cabaf951200ab6fe519f8ab104521f0aab0a529e8aa311529e0a9918521dca8d22511d89d8e0703553a76378b81c0d14c1dcdeae070339247837cb81c0cc469e8df8e0703290a7e37fb81c0c8281381c0c7282b81c0c5284381c0c3285b81c0c1287381c0bf288b81c0bd28a381c0bb28bb81c0b928d381c0b628f381c0b3290b81c0b0292b81c0ad295381c0aa297b81c0a629ab81c0a229e381c09e2a1381c09a2a4381c0962a7381c0932a9b81c0912abb81c0912adb81c0902af381c0902b1381c0912) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13335 :=
  Segment.checked (readColumns 128 0x25ce07016ca5ae070160a58e070154a54e070148a52e070261304f393b81c0974b934e4ae0702552a4a391b81c0944a120e40e07024d264638eb81c09249110e36e070245224238bb81c09048100e28e07023d1e3e388381c0b75ba391c3c486381c0b75ba391c3b484381c0b75ba351a39481381c0c8620e0df8e070349843737ab81c0d8618d8dd6e07037990353680d05b634171b81c033273b81c033276381c033278381c03327a381c03327c381c03327e381c03427fb81c034281b81c035283381c036284b81c037286381c038287381c039288381c03b289381c03c28a381c03e28ab81c04028b381c04228bb81c04428c381c04628cb81c04828cb81c04a28cb81c04d28c381c05028bb81c05328b381c05628a381c059289381c05c288381c060286b81c063285b81c067284b81c06b283b81c06f282b81c074281b81c078280b81c07d27fb81c08127eb81c08627e381c08b27d381c09127c381c09627bb81c09c27b381c0a127a381c0a7279b81c0ae278b81c0b5277b81c0bc276381c0c4274381c0cf20000000000000000000000000000000000006cb085c0be172381c0bc273381c0bb274b81c0ba275b81c0bb276b81c0bc277b81c0bd278381c0bf278b81c0c1279381c0c3279381c0c6278b81c0ca2803d1d4e07033ce0cf172381c0d5384bac614e3185b81c0da286381c0d5286381c0d0286b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨200,208,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 12980 :=
  Segment.checked (readColumns 128 0x84b81c0ca284b81c0c6284b81c0c3284b81c0c0284381c0bd284381c0ba284381c0b8284381c0b5283b81c0b2283b81c0b0283b81c0ae283381c0ab283381c0a9282b81c0a7282b81c0a5282381c0a3281b81c0a1281381c09f281381c09d280b81c09b27fb81c09a27f381c09827e381c09727db81c09627cb81c09527bb81c09427b381c09327a381c092279381c092278381c091277381c091275b81c090274b81c091273381c091271b81c0912702485ba9316ca505aa9516825c5969916226c5769f1562a0401cce017bb81c0d8280b81c0d5284b81c0d2288b81c0d128bb81c0cf28eb81c0ce291381c0cd294381c0cc296b81c0cb298b81c0cb29b381c0cb29d381c0ca29f381c0ca2a1381c0ca2a2b81c0cb2a4b81c0cb2a6381c0cc2a7b81c0cc2a9381c0cd2aab81c0ce2ac381c0ce2ad381c0cf2aeb81c0d02afb81c0d12b0b81c0d22b1381c0d32b2381c0d42b2b81c0d62b3381c0d72b3b81c0d82b3b81c0d92b3b81c0da2b4381c0db2b4381c0dc2b3b81c0dd2b3b81c0de2b33806cce21b2b986c8ea1b13b930862b0bcd3a812afbe1407e2ae3f5467b2ad40d48792abc254a772a9c414a762a7c5d4a742a4c7d4a732a04ad48722501c85d8e0703593273378b81c0d2491d4deae07033d167837cb81c0cd27e381c0cb27fb81c0c9281381c0c8282b81c0c6284381c0c4285381c0c2286b81c0c0288381c0be289b81c0bc28b381c0ba28cb81c0b728e381c0b5290381c0b2291b81c0af293b81c0ac296381c0a9299381c0a629c381c0a22a0381c09f2a3b81c09b2a7b81c0982aa381c0972acb81c0962aeb81c0952b0381c0942b2381c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13049 :=
  Segment.checked (readColumns 128 0x256e070164a54e070158a52e07014ca50e0702613050393381c0974b934e48e0702552a4a391b81c0944a120e42e07024d264538f381c0924910ce38e070245224138cb81c090480fce2ce07023d1e3d389b81c0b75ba391c3b487b81c0b75ba351a39485b81c0b65b2311838483b81c0cb65b0582b65b22d1636681381c0cc5f0d4df8e07034d7e3437ab81c0d8610ccdd6e0703798c323678c45b231171381c030273381c030275b81c030277b81c030279b81c03027bb81c03027d381c03127f381c031280b81c032282381c033283b81c034284b81c035285b81c036286381c038287381c03a287b81c03b287b81c03d288381c03f288381c041288381c043288381c046287b81c048287b81c04b287381c04e286b81c051285b81c054284b81c057284381c05b283381c05f282381c063281b81c067280b81c06b27fb81c06f27f381c07427eb81c07827db81c07d27d381c08227cb81c08727c381c08c27bb81c09227b381c09727ab81c09d27a381c0a327a381c0a9279b81c0af278b81c0b6278381c0bd276b81c0c5274b81c0cf2000000000000000000000000000000000000693205bac11702f85c8e0702f09cce0702f09d0e0702f09d4e0702f49d6e0702f89d8e0703009dae0703089dae0703109d8e07031c9d4e07032c9cee07033c9fef671b81c0d5382bb460ee4184381c0db284381c0d6284b81c0d1284b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨192,208,160,192,73728,98304⟩ := (cutF 86016 (cutA 200 (cutF 79872 (cutB 176 b0_ok b1_ok) (cutB 176 b2_ok b3_ok)) (cutF 79872 (cutB 176 b4_ok b5_ok) (cutB 176 b6_ok b7_ok))) (cutA 200 (cutF 92160 (cutB 176 b8_ok b9_ok) b10_ok) (cutF 92160 (cutB 176 b11_ok b12_ok) b13_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
