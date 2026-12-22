import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib


/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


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

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid
open scoped ENNReal
noncomputable section

def S : ℤ := 65536
def divSpan (d : ℤ) (I : IntSpan) : IntSpan := ⟨I.lo / d, -((-I.hi) / d)⟩

theorem div_mem {d : ℤ} (hd : 0 < d) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (divSpan d I).Contains (x / d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl : ((I.lo/d:ℤ):ℝ)*(d:ℝ) ≤ (I.lo:ℝ) := by
    exact_mod_cast Int.ediv_mul_le I.lo hd.ne'
  have hu₀ : (((-I.hi)/d:ℤ):ℝ)*(d:ℝ) ≤ -(I.hi:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (-I.hi) hd.ne'
  have hu : (I.hi:ℝ) ≤ ((-((-I.hi)/d):ℤ):ℝ)*d := by push_cast; linarith only [hu₀]
  exact ⟨(le_div_iff₀ hd').mpr (hl.trans hx.1), (div_le_iff₀ hd').mpr (hx.2.trans hu)⟩

def times (I J : IntSpan) := divSpan S (I.mul J)
def sq (I : IntSpan) := divSpan S I.square
def cube (I : IntSpan) := times (sq I) I
def ratScale (num den : ℕ) (I : IntSpan) := divSpan den (I.scale num)

theorem times_mem {I J : IntSpan} {x y : ℝ}
    (hx : I.Contains ((S:ℝ)*x)) (hy : J.Contains ((S:ℝ)*y)) :
    (times I J).Contains ((S:ℝ)*(x*y)) := by
  have h := div_mem (show 0<S by decide) (IntSpan.mul_mem hx hy)
  unfold times
  convert h using 1 <;> norm_num [S] <;> ring

theorem sq_mem {I : IntSpan} {x : ℝ} (hx : I.Contains ((S:ℝ)*x)) :
    (sq I).Contains ((S:ℝ)*x^2) := by
  have h := div_mem (show 0<S by decide) (IntSpan.square_mem hx)
  unfold sq
  convert h using 1 <;> norm_num [S] <;> ring

theorem cube_mem {I : IntSpan} {x : ℝ} (hx : I.Contains ((S:ℝ)*x)) :
    (cube I).Contains ((S:ℝ)*x^3) := by
  have h := times_mem (sq_mem hx) hx
  simpa only [cube,pow_succ] using h

theorem ratScale_mem {I : IntSpan} {x : ℝ} (n d : ℕ) (hd : 0<d)
    (hx : I.Contains ((S:ℝ)*x)) : (ratScale n d I).Contains ((S:ℝ)*((n:ℝ)/d*x)) := by
  have h := div_mem (show (0:ℤ)<d by exact_mod_cast hd) (scale_mem n hx)
  unfold ratScale
  convert h using 1 <;> push_cast <;> ring

-- The integer error matches midpoint_screen.py: Lipschitz expansion plus
-- two ticks from the checked sine table.
def err (r : ℕ) : ℤ := 2 + (65536*(r:ℤ)*22+3584-1)/3584
def phaseSpan (k r : ℕ) : IntSpan :=
  let q := sample QuinticPaired.quarter k
  ⟨max (-S) (q-err r), min S (q+err r)⟩

theorem phaseSpan_mem (k r : ℕ) (t : ℝ) (ht : |t-angle k| ≤ angle r) :
    (phaseSpan k r).Contains ((S:ℝ)*Real.sin t) := by
  have htr := (Real.abs_sin_sub_sin_le t (angle k)).trans ht
  have hs := sample_correct QuinticPaired.quarter QuinticPaired.quarter_valid k
  have hpi : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d6]
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hround : (65536*(r:ℤ)*22) ≤ ((65536*(r:ℤ)*22+3584-1)/3584)*3584 := by omega
  have hround' : (65536*(r:ℝ)*22) ≤ (((65536*(r:ℤ)*22+3584-1)/3584:ℤ):ℝ)*3584 := by exact_mod_cast hround
  have hscale : 65536*angle r ≤ (err r:ℝ)-2 := by
    unfold angle err
    push_cast
    linarith only [hround',mul_nonneg hr (sub_nonneg.mpr hpi)]
  have h1 := (abs_le.mp htr).1
  have h2 := (abs_le.mp htr).2
  have h3 := (abs_le.mp hs).1
  have h4 := (abs_le.mp hs).2
  have hn := Real.neg_one_le_sin t
  have hp := Real.sin_le_one t
  simp only [phaseSpan,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_neg,Int.cast_sub,Int.cast_add,max_le_iff,le_min_iff,S]
  norm_num only [Int.cast_ofNat]
  exact ⟨⟨by norm_num at hn ⊢; linarith only [hn],by linarith only [h1,h3,hscale]⟩,
    ⟨by linarith only [hp],by linarith only [h2,h4,hscale]⟩⟩

def midpointTest (y x z v a b f h : IntSpan) : IntSpan :=
  let h2 := sq h
  let h3 := times h2 h
  let h4 := sq h2
  let h6 := times h2 h4
  let term1 := sq ((times v y).add (times (times h f) a))
  let term2 := ratScale 4 27 (times (times (cube f) y) (cube z))
  let term3 := ratScale 4 3 (times (times h2 (sq f)) (sq z))
  let term4 := (times (times h3 x) v).scale 4
  let term5 := (times (times h4 f) b).scale 4
  let term6 := h6.scale 4
  ((((term1.add term2).sub term3).add term4).add term5).sub term6

theorem midpointTest_mem {Y X Z V A B F H : IntSpan} {y x z v a b f h : ℝ}
    (hy : Y.Contains ((S:ℝ)*y)) (hx : X.Contains ((S:ℝ)*x))
    (hz : Z.Contains ((S:ℝ)*z)) (hv : V.Contains ((S:ℝ)*v))
    (ha : A.Contains ((S:ℝ)*a)) (hb : B.Contains ((S:ℝ)*b))
    (hf : F.Contains ((S:ℝ)*f)) (hh : H.Contains ((S:ℝ)*h)) :
    (midpointTest Y X Z V A B F H).Contains
      ((S:ℝ)*((v*y+h*f*a)^2+4/27*f^3*y*z^3-4/3*h^2*f^2*z^2+
        4*h^3*x*v+4*h^4*f*b-4*h^6)) := by
  have h2 := sq_mem hh
  have h3 := times_mem h2 hh
  have h4 := sq_mem h2
  have h6 := times_mem h2 h4
  have hsum : ((times V Y).add (times (times H F) A)).Contains ((S:ℝ)*(v*y+h*f*a)) := by
    convert add_mem (times_mem hv hy) (times_mem (times_mem hh hf) ha) using 1 <;> ring
  have t1 := sq_mem hsum
  have t2 := ratScale_mem 4 27 (by decide) (times_mem (times_mem (cube_mem hf) hy) (cube_mem hz))
  have t3 := ratScale_mem 4 3 (by decide) (times_mem (times_mem h2 (sq_mem hf)) (sq_mem hz))
  have t4 := scale_mem 4 (times_mem (times_mem h3 hx) hv)
  have t5 := scale_mem 4 (times_mem (times_mem h4 hf) hb)
  have t6 := scale_mem 4 h6
  have hAll := sub_mem (add_mem (add_mem (sub_mem (add_mem t1 t2) t3) t4) t5) t6
  convert hAll using 1 <;> norm_num [midpointTest] <;> ring

-- A finite box check can use this lower bound with (i,j) in the mesh:
-- y=sin(5θ+α), x=cos(5θ+α), z=sin(3θ+α), v=sin(2θ+α+β),
-- a=sin(2θ), b=cos(2θ), f in [f0/S,f1/S], h=(2j+1-448)/256.
-- Expand the square to recover exactly the OMA midpoint polynomial.
-- No assertion about the total number of marks is made in this draft.
/-- One parameter cell: its angular centers and half widths are integer
multiples of π/512; the coefficient interval uses ticks of 1/65536. -/
def cellLower (a b da db : ℕ) (f0 f1 : ℤ) (i j : ℕ) : IntSpan :=
  let k := 2*i+1
  midpointTest (phaseSpan (5*k+a) da) (phaseSpan (5*k+a+256) da)
    (phaseSpan (3*k+a) da) (phaseSpan (2*k+a+b) (da+db))
    (phaseSpan (2*k) 0) (phaseSpan (2*k+256) 0)
    ⟨f0,f1⟩ (point ((2*(j:ℤ)+1-448)*256))

theorem cellLower_pos (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a| ≤ angle da) (hβ : |β-angle b| ≤ angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f)) (i j : ℕ)
    (ok : 0 < (cellLower a b da db f0 f1 i j).lo) :
    let θ := (2*(i:ℝ)+1)*(Real.pi/512)
    let h := (2*(j:ℝ)+1-448)*(1/256)
    0 < Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
  let k := 2*i+1
  let θ := angle k
  let h := (2*(j:ℝ)+1-448)*(1/256)
  have hy : |5*θ+α-angle (5*k+a)| ≤ angle da := by
    have e : 5*θ+α-angle (5*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hx : |5*θ+α+Real.pi/2-angle (5*k+a+256)| ≤ angle da := by
    have e : 5*θ+α+Real.pi/2-angle (5*k+a+256) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hz : |3*θ+α-angle (3*k+a)| ≤ angle da := by
    have e : 3*θ+α-angle (3*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hv : |2*θ+α+β-angle (2*k+a+b)| ≤ angle (da+db) := by
    have H := (abs_add_le (α-angle a) (β-angle b)).trans (add_le_add hα hβ)
    have e : 2*θ+α+β-angle (2*k+a+b) = (α-angle a)+(β-angle b) := by dsimp [θ,angle]; push_cast; ring
    have e' : angle (da+db) = angle da+angle db := by unfold angle; push_cast; ring
    rwa [e,e']
  have ha : |2*θ-angle (2*k)| ≤ angle 0 := by
    have e : 2*θ=angle (2*k) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hb : |2*θ+Real.pi/2-angle (2*k+256)| ≤ angle 0 := by
    have e : 2*θ+Real.pi/2=angle (2*k+256) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hh : (point ((2*(j:ℤ)+1-448)*256)).Contains ((S:ℝ)*h) := by
    convert point_mem ((2*(j:ℤ)+1-448)*256) using 1
    unfold S h
    push_cast
    ring
  have Y := phaseSpan_mem _ _ _ hy
  have X := phaseSpan_mem _ _ _ hx
  have Z := phaseSpan_mem _ _ _ hz
  have V := phaseSpan_mem _ _ _ hv
  have A := phaseSpan_mem _ _ _ ha
  have B := phaseSpan_mem _ _ _ hb
  rw [Real.sin_add_pi_div_two] at X B
  have H := midpointTest_mem Y X Z V A B hf hh
  have lo : 0 < ((cellLower a b da db f0 f1 i j).lo:ℝ) := by exact_mod_cast ok
  have pos := lo.trans_le H.1
  have pp : 0 < (Real.sin (2*θ+α+β)*Real.sin (5*θ+α)+h*f*Real.sin (2*θ))^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 -
      4/3*h^2*f^2*Real.sin (3*θ+α)^2 +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β)+
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    exact (mul_pos_iff_of_pos_left (by norm_num [S] : 0 < (S:ℝ))).mp pos
  dsimp only
  have et : θ=(2*(i:ℝ)+1)*(Real.pi/512) := by unfold θ angle k; push_cast; ring
  rw [←et]
  change 0 < _
  dsimp [h] at pp
  nlinarith only [pp]

def marks (a b da db : ℕ) (f0 f1 : ℤ) (j : ℕ) : Finset ℕ :=
  (Finset.range 256).filter fun i => 0 < (cellLower a b da db f0 f1 i j).lo

def markCount (a b da db : ℕ) (f0 f1 : ℤ) : ℕ :=
  ∑ j ∈ Finset.range 448, (marks a b da db f0 f1 j).card

theorem witness_of_checked_count (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a| ≤ angle da) (hβ : |β-angle b| ≤ angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f))
    (count : 25992 ≤ markCount a b da db f0 f1) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  refine ⟨marks a b da db f0 f1,fun _ _ => Finset.filter_subset ..,?_,count⟩
  intro j hj i hi
  exact cellLower_pos a b da db f0 f1 α β f hα hβ hf i j (Finset.mem_filter.mp hi).2

end
end EHP.Certificates.QuinticMidpoint

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid
open scoped ENNReal

def bandLower (a b da db : ℕ) (f0 f1 : ℤ) (i l u : ℕ) : IntSpan :=
  let k := 2*i+1
  midpointTest (phaseSpan (5*k+a) da) (phaseSpan (5*k+a+256) da)
    (phaseSpan (3*k+a) da) (phaseSpan (2*k+a+b) (da+db))
    (phaseSpan (2*k) 0) (phaseSpan (2*k+256) 0)
    ⟨f0,f1⟩ ⟨(2*(l:ℤ)+1-448)*256,(2*((u-1:ℕ):ℤ)+1-448)*256⟩

structure Band where
  angle : ℕ
  lo : ℕ
  hi : ℕ
  deriving Inhabited

def bandGood (a b da db : ℕ) (f0 f1 : ℤ) (w : Band) : Bool :=
  decide (w.angle < 256 ∧ w.lo < w.hi ∧ w.hi ≤ 448 ∧
    0 < (bandLower a b da db f0 f1 w.angle w.lo w.hi).lo)

def bandsSorted : List Band → Bool
  | [] => true
  | [_] => true
  | w :: w' :: tail => decide (w.angle < w'.angle ∨ (w.angle = w'.angle ∧ w.hi ≤ w'.lo)) &&
      bandsSorted (w'::tail)

def countBands : List Band → ℕ
  | [] => 0
  | w::ws => (w.hi-w.lo)+countBands ws

theorem bandLower_pos (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a| ≤ angle da) (hβ : |β-angle b| ≤ angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f)) (i l u j : ℕ) (hlj : l ≤ j) (hju : j < u)
    (ok : 0 < (bandLower a b da db f0 f1 i l u).lo) :
    let θ := (2*(i:ℝ)+1)*(Real.pi/512)
    let h := (2*(j:ℝ)+1-448)*(1/256)
    0 < Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
  let k := 2*i+1
  let θ := angle k
  let h := (2*(j:ℝ)+1-448)*(1/256)
  have hy : |5*θ+α-angle (5*k+a)| ≤ angle da := by
    have e : 5*θ+α-angle (5*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hx : |5*θ+α+Real.pi/2-angle (5*k+a+256)| ≤ angle da := by
    have e : 5*θ+α+Real.pi/2-angle (5*k+a+256) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hz : |3*θ+α-angle (3*k+a)| ≤ angle da := by
    have e : 3*θ+α-angle (3*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hv : |2*θ+α+β-angle (2*k+a+b)| ≤ angle (da+db) := by
    have H := (abs_add_le (α-angle a) (β-angle b)).trans (add_le_add hα hβ)
    have e : 2*θ+α+β-angle (2*k+a+b) = (α-angle a)+(β-angle b) := by dsimp [θ,angle]; push_cast; ring
    have e' : angle (da+db) = angle da+angle db := by unfold angle; push_cast; ring
    rwa [e,e']
  have ha : |2*θ-angle (2*k)| ≤ angle 0 := by
    have e : 2*θ=angle (2*k) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hb : |2*θ+Real.pi/2-angle (2*k+256)| ≤ angle 0 := by
    have e : 2*θ+Real.pi/2=angle (2*k+256) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hh : (⟨(2*(l:ℤ)+1-448)*256,(2*((u-1:ℕ):ℤ)+1-448)*256⟩:IntSpan).Contains ((S:ℝ)*h) := by
    have hlow : (l:ℝ) ≤ j := by exact_mod_cast hlj
    have hup : (j:ℝ) ≤ (u-1:ℕ) := by exact_mod_cast (show j ≤ u-1 by omega)
    simp only [IntSpan.Contains,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,S,h]
    constructor <;> norm_num <;> linarith
  have Y := phaseSpan_mem _ _ _ hy
  have X := phaseSpan_mem _ _ _ hx
  have Z := phaseSpan_mem _ _ _ hz
  have V := phaseSpan_mem _ _ _ hv
  have A := phaseSpan_mem _ _ _ ha
  have B := phaseSpan_mem _ _ _ hb
  rw [Real.sin_add_pi_div_two] at X B
  have H := midpointTest_mem Y X Z V A B hf hh
  have lo : 0 < ((bandLower a b da db f0 f1 i l u).lo:ℝ) := by exact_mod_cast ok
  have pos := lo.trans_le H.1
  have pp : 0 < (Real.sin (2*θ+α+β)*Real.sin (5*θ+α)+h*f*Real.sin (2*θ))^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 -
      4/3*h^2*f^2*Real.sin (3*θ+α)^2 +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β)+
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    exact (mul_pos_iff_of_pos_left (by norm_num [S] : 0 < (S:ℝ))).mp pos
  dsimp only
  have et : θ=(2*(i:ℝ)+1)*(Real.pi/512) := by unfold θ angle k; push_cast; ring
  rw [←et]
  change 0 < _
  dsimp [h] at pp
  nlinarith only [pp]

def bandMarks (bs : List Band) (j : ℕ) : Finset ℕ :=
  match bs with
  | [] => ∅
  | w::ws => if w.lo ≤ j ∧ j < w.hi then insert w.angle (bandMarks ws j) else bandMarks ws j

theorem mem_bandMarks (bs : List Band) (j i : ℕ) :
    i ∈ bandMarks bs j ↔ ∃ w ∈ bs, w.angle=i ∧ w.lo≤j ∧ j<w.hi := by
  induction bs with
  | nil => simp [bandMarks]
  | cons w ws ih =>
    by_cases h : w.lo ≤ j ∧ j<w.hi
    · rw [bandMarks,if_pos h,Finset.mem_insert,ih]
      constructor
      · rintro (e|⟨v,hv,e,hl,hu⟩)
        · exact ⟨w,by simp,e.symm,h.1,h.2⟩
        · exact ⟨v,by simp [hv],e,hl,hu⟩
      · rintro ⟨v,hv,e,hl,hu⟩
        rcases List.mem_cons.mp hv with rfl|hv
        · exact Or.inl e.symm
        · exact Or.inr ⟨v,hv,e,hl,hu⟩
    · rw [bandMarks,if_neg h,ih]
      constructor
      · rintro ⟨v,hv,e,hl,hu⟩
        exact ⟨v,by simp [hv],e,hl,hu⟩
      · rintro ⟨v,hv,e,hl,hu⟩
        rcases List.mem_cons.mp hv with rfl|hv
        · exact (h ⟨hl,hu⟩).elim
        · exact ⟨v,hv,e,hl,hu⟩

def precedes (w v : Band) : Prop :=
  w.angle<v.angle ∨ (w.angle=v.angle ∧ w.hi≤v.lo)

theorem precedes_trans {w v q : Band} (h1 : precedes w v) (h2 : precedes v q)
    (hv : v.lo<v.hi) : precedes w q := by
  unfold precedes at *
  rcases h1 with h1|⟨h1,h1'⟩ <;> rcases h2 with h2|⟨h2,h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_eq h2)
  · exact Or.inl (h1.trans_lt h2)
  · exact Or.inr ⟨h1.trans h2,by omega⟩

theorem sorted_later (w : Band) (ws : List Band)
    (hvalid : ∀ v ∈ ws, v.lo<v.hi) (h : bandsSorted (w::ws)=true) :
    ∀ v ∈ ws, precedes w v := by
  induction ws generalizing w with
  | nil => simp
  | cons q qs ih =>
    have hh : precedes w q ∧ bandsSorted (q::qs)=true := by
      simpa [bandsSorted,precedes] using h
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hh.1
    · exact precedes_trans hh.1 (ih q (fun x hx=>hvalid x (by simp [hx])) hh.2 v hv)
        (hvalid q (by simp))

open Finset in
theorem bandMarks_count (bs : List Band)
    (valid : ∀ w ∈ bs, w.angle<256 ∧ w.lo<w.hi ∧ w.hi≤448)
    (sorted : bandsSorted bs=true) :
    ∑ j ∈ range 448,(bandMarks bs j).card = countBands bs := by
  induction bs with
  | nil => simp [bandMarks,countBands]
  | cons w ws ih =>
    have hw := valid w (by simp)
    have hws : ∀ v ∈ ws, v.angle<256 ∧ v.lo<v.hi ∧ v.hi≤448 := fun v hv=>valid v (by simp [hv])
    have hs : bandsSorted ws=true := by
      cases ws with
      | nil => rfl
      | cons q qs =>
          change (decide (w.angle < q.angle ∨ (w.angle=q.angle ∧ w.hi≤q.lo)) && bandsSorted (q::qs)) = true at sorted
          simp only [Bool.and_eq_true] at sorted
          exact sorted.2
    have nonmem (j : ℕ) (hj : w.lo≤j ∧ j<w.hi) : w.angle ∉ bandMarks ws j := by
      intro h
      obtain ⟨v,hv,he,hl,hu⟩ := (mem_bandMarks ws j w.angle).mp h
      have hprec := sorted_later w ws (fun v hv=>(hws v hv).2.1) sorted v hv
      unfold precedes at hprec
      rcases hprec with hlt|⟨heq,hsep⟩ <;> omega
    have hcard (j : ℕ) : (bandMarks (w::ws) j).card =
        (bandMarks ws j).card + (if w.lo≤j ∧ j<w.hi then 1 else 0) := by
      by_cases hj : w.lo≤j ∧ j<w.hi
      · simp [bandMarks,hj,Finset.card_insert_of_notMem (nonmem j hj)]
      · simp [bandMarks,hj]
    rw [Finset.sum_congr rfl (fun j _=>hcard j),Finset.sum_add_distrib,ih hws hs]
    have he : (∑ j ∈ range 448, if w.lo≤j ∧ j<w.hi then (1:ℕ) else 0) = w.hi-w.lo := by
      rw [←Finset.card_filter]
      have ee : (range 448).filter (fun j=>w.lo≤j ∧ j<w.hi) = Finset.Ico w.lo w.hi := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
        omega
      rw [ee,Nat.card_Ico]
    rw [he]
    simp [countBands,Nat.add_comm]

theorem witness_of_bands (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a|≤angle da) (hβ : |β-angle b|≤angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f))
    (bs : List Band) (valid : bs.all (bandGood a b da db f0 f1)=true)
    (sorted : bandsSorted bs=true) (count : 25992≤countBands bs) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  have hv (w : Band) (hw : w∈bs) : w.angle<256 ∧ w.lo<w.hi ∧ w.hi≤448 ∧
      0 < (bandLower a b da db f0 f1 w.angle w.lo w.hi).lo := by
    simpa [bandGood] using List.all_eq_true.mp valid w hw
  refine ⟨bandMarks bs,?_,?_,?_⟩
  · intro j hj i hi
    obtain ⟨w,hw,rfl,hlo,hhi⟩ := (mem_bandMarks bs j i).mp hi
    exact Finset.mem_range.mpr (hv w hw).1
  · intro j hj i hi
    obtain ⟨w,hw,rfl,hlo,hhi⟩ := (mem_bandMarks bs j i).mp hi
    exact bandLower_pos a b da db f0 f1 α β f hα hβ hf w.angle w.lo w.hi j hlo hhi (hv w hw).2.2.2
  · rw [bandMarks_count bs (fun w hw=>⟨(hv w hw).1,(hv w hw).2.1,(hv w hw).2.2.1⟩) sorted]
    exact count


end EHP.Certificates.QuinticMidpoint

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid
def bandGoodHoist (f f2 f3 : IntSpan) (a b da db : ℕ) (g : ℕ × List (ℕ × ℕ)) : Bool :=
  let i := g.1
  decide (i < 256) &&
  let k := 2*i+1
  let y := phaseSpan (5*k+a) da
  let x := phaseSpan (5*k+a+256) da
  let z := phaseSpan (3*k+a) da
  let v := phaseSpan (2*k+a+b) (da+db)
  let aa := phaseSpan (2*k) 0
  let bb := phaseSpan (2*k+256) 0
  let vy := times v y
  let t2 := ratScale 4 27 (times (times f3 y) (cube z))
  let z2 := sq z
  g.2.all fun (l, u) =>
    l < u && u ≤ 448 &&
    let h : IntSpan := ⟨(2*(l:ℤ)+1-448)*256, (2*((u-1:ℕ):ℤ)+1-448)*256⟩
    let h2 := sq h
    let h3 := times h2 h
    let h4 := sq h2
    let h6 := times h2 h4
    let term1 := sq ((vy).add (times (times h f) aa))
    let term3 := ratScale 4 3 (times (times h2 f2) z2)
    let term4 := (times (times h3 x) v).scale 4
    let term5 := (times (times h4 f) bb).scale 4
    let term6 := h6.scale 4
    let res := ((((term1.add t2).sub term3).add term4).add term5).sub term6
    decide (0 < res.lo)


def flattenGroups (gs : List (ℕ × List (ℕ × ℕ))) : List Band :=
  gs.flatMap fun g => g.2.map fun w => ⟨g.1,w.1,w.2⟩

theorem group_check_sound (a b da db : ℕ) (f0 f1 : ℤ)
    (gs : List (ℕ × List (ℕ × ℕ)))
    (valid : gs.all (bandGoodHoist ⟨f0,f1⟩ (sq ⟨f0,f1⟩) (cube ⟨f0,f1⟩) a b da db) = true) :
    (flattenGroups gs).all (bandGood a b da db f0 f1) = true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨g,hg,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have ok := List.all_eq_true.mp valid g hg
  simp only [bandGoodHoist, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hh := List.all_eq_true.mp ok.2 v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact decide_eq_true ⟨ok.1,hh.1.1,hh.1.2,hh.2⟩

theorem witness_of_grouped_bands (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a|≤angle da) (hβ : |β-angle b|≤angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f))
    (gs : List (ℕ × List (ℕ × ℕ)))
    (valid : gs.all (bandGoodHoist ⟨f0,f1⟩ (sq ⟨f0,f1⟩) (cube ⟨f0,f1⟩) a b da db) = true)
    (sorted : bandsSorted (flattenGroups gs)=true)
    (count : 25992≤countBands (flattenGroups gs)) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  exact witness_of_bands a b da db f0 f1 α β f hα hβ hf (flattenGroups gs)
    (group_check_sound a b da db f0 f1 gs valid) sorted count

end EHP.Certificates.QuinticMidpoint

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid

set_option maxRecDepth 60000 in
def cellGroups0 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨7, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨8, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨9, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨13, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨14, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨16, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨17, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨18, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨19, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨20, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨21, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨22, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨23, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨25, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨27, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨29, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨32, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨33, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨34, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨35, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨36, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨37, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨38, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨39, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨40, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨42, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨43, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨44, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨45, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨46, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨47, [(136,140),(140,144),(144,148),(220,224),(224,228),(228,232)]⟩,
  ⟨48, [(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160)]⟩,
  ⟨49, [(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164)]⟩,
  ⟨50, [(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨51, [(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨52, [(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨53, [(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨54, [(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨55, [(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨56, [(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨57, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨58, [(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨59, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨60, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨61, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨62, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨63, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨64, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨65, [(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨66, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨67, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨68, [(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨69, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨70, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨71, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨72, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨73, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(164,168),(168,172),(172,176),(176,180),(180,184),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨75, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨76, [(224,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨77, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨78, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨79, [(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨80, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨81, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(208,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨83, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨84, [(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨85, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨86, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨88, [(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨91, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨92, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨93, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨94, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨95, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨96, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨97, [(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨98, [(220,224),(224,228),(228,232)]⟩,
  ⟨106, [(204,208)]⟩,
  ⟨107, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨108, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨109, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨111, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨112, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨113, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨114, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨118, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(176,184),(184,192),(192,256)]⟩,
  ⟨120, [(176,192),(192,256)]⟩,
  ⟨121, [(176,192),(192,256),(256,260)]⟩,
  ⟨122, [(176,192),(192,256),(256,260)]⟩,
  ⟨123, [(176,192),(192,256),(256,264)]⟩,
  ⟨124, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨129, [(184,192),(192,256),(256,272)]⟩,
  ⟨130, [(184,192),(192,256),(256,272)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨135, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨140, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨141, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨142, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨143, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨144, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨145, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨146, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨147, [(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨148, [(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨151, [(220,224)]⟩,
  ⟨152, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨155, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨157, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨158, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨159, [(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨160, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨161, [(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨162, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨163, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨164, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨165, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨166, [(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨167, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨168, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨169, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨170, [(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨173, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨174, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨175, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨176, [(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨177, [(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨178, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨179, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨180, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨181, [(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨182, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨183, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨184, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨185, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨186, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨187, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨188, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(204,208),(208,216),(216,224),(224,232),(232,240)]⟩,
  ⟨205, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨207, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,256)]⟩,
  ⟨212, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,256)]⟩,
  ⟨213, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨214, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨215, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨216, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨217, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨218, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨219, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨220, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨221, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨222, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨223, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(94,96),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨228, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨229, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨230, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨231, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨232, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨233, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨234, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨235, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨236, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨237, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨238, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨243, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨246, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨247, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224)]⟩,
  ⟨253, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨255, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 28 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨2, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨3, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨7, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨8, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨9, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨10, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨13, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨14, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨15, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨16, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨17, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨18, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨19, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨20, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨21, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨22, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨23, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨25, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨27, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨29, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨32, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨33, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨34, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨35, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨36, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨37, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨38, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨39, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨40, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨42, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨43, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨44, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨45, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨46, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨47, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(220,224),(224,228),(228,232)]⟩,
  ⟨48, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152)]⟩,
  ⟨49, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160)]⟩,
  ⟨50, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168)]⟩,
  ⟨51, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨52, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨53, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨54, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨55, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨56, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨57, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨58, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨59, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨60, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨61, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨62, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨63, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨64, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨65, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨66, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨67, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨68, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨69, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(276,280),(280,284)]⟩,
  ⟨70, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨71, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨72, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(244,248),(248,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,192),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨75, [(168,172),(172,176),(176,180),(180,184),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨76, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨77, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨78, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(216,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨80, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨81, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨82, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨83, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨84, [(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨85, [(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨91, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨92, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨93, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨94, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨95, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨96, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨97, [(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨98, [(220,224),(224,228),(228,232)]⟩,
  ⟨108, [(200,204),(204,208),(208,212)]⟩,
  ⟨109, [(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨110, [(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨111, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨112, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨113, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨114, [(184,188),(188,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨115, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨116, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨117, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨119, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(180,184),(184,192),(192,256)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨127, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨128, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨129, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨131, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨132, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨133, [(192,256),(256,264),(264,272)]⟩,
  ⟨134, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨140, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨141, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨142, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨143, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨144, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨145, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨146, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨147, [(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨148, [(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨151, [(220,224)]⟩,
  ⟨152, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨155, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨157, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨158, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨159, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨160, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨161, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨162, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨163, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨164, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨165, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨166, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨167, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨168, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨169, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨170, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨171, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨172, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨173, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨174, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨175, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨176, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨177, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨178, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨179, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨180, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨181, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨182, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨183, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨184, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨185, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨186, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨187, [(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨188, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(204,208),(208,224),(224,240)]⟩,
  ⟨205, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨207, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨211, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨212, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨213, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨214, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨215, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨216, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨217, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨218, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨219, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨220, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨221, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨223, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨228, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨229, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨230, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨232, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨233, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨235, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨236, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨237, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224)]⟩,
  ⟨253, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨255, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 28 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396)]⟩,
  ⟨2, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨3, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨5, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨8, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨11, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨12, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨13, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨14, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨15, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨16, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨17, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨18, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨19, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨20, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨21, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨22, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨23, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨24, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨25, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨26, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨27, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨28, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨29, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨32, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨33, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨34, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨35, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨36, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨37, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨38, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨39, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨40, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨43, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨44, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨45, [(208,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨46, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨47, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(216,224),(224,228),(228,232)]⟩,
  ⟨48, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨49, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨50, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨51, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨52, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176)]⟩,
  ⟨53, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨54, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨55, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨56, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨57, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨58, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨59, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨60, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨61, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨62, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨63, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨64, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨65, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨66, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨67, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨68, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨69, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨70, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨71, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨72, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(244,248),(248,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨74, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,192),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨75, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨76, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨77, [(166,168),(168,170),(170,172),(172,174),(174,176),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨78, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨80, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨81, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨82, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨83, [(208,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨84, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨86, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨87, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(208,224),(224,240),(240,256),(256,272),(272,280)]⟩,
  ⟨91, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨92, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨93, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨94, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨95, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨96, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨97, [(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨98, [(220,224),(224,228),(228,232)]⟩,
  ⟨110, [(204,208),(208,212)]⟩,
  ⟨111, [(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨112, [(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨113, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨114, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨115, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨116, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨117, [(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨118, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨119, [(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨120, [(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨121, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨123, [(184,192),(192,256)]⟩,
  ⟨124, [(184,192),(192,256),(256,260)]⟩,
  ⟨125, [(184,192),(192,256),(256,260)]⟩,
  ⟨126, [(184,192),(192,256),(256,260)]⟩,
  ⟨127, [(184,192),(192,256),(256,264)]⟩,
  ⟨128, [(188,192),(192,256),(256,264)]⟩,
  ⟨129, [(188,192),(192,256),(256,264)]⟩,
  ⟨130, [(192,256),(256,264)]⟩,
  ⟨131, [(192,256),(256,264),(264,268)]⟩,
  ⟨132, [(192,256),(256,264),(264,268)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨141, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨142, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨143, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨144, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨145, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨146, [(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨147, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨151, [(220,224)]⟩,
  ⟨152, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨155, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨157, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨158, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨159, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨160, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨161, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨162, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨163, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨164, [(146,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨165, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨166, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨167, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨168, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨169, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨171, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨172, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨173, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨174, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨175, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨176, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨177, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨178, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨179, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨180, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨181, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨182, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨183, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨184, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨185, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨186, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨187, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨188, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨189, [(162,164),(164,166)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(204,208),(208,224),(224,240)]⟩,
  ⟨205, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨207, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(170,172),(172,174),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256)]⟩,
  ⟨211, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨213, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨214, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨215, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨216, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨217, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨218, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨219, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨223, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨228, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨229, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨230, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨231, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨233, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨234, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨235, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨236, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨238, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨246, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨247, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨253, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨255, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 28 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨2, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨3, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396)]⟩,
  ⟨5, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨6, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨9, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨10, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨11, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨12, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨14, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨15, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨16, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨17, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨18, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨19, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨20, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨21, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨22, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨23, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨24, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨25, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨26, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨27, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨28, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨29, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨30, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨31, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨32, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨33, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨34, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨35, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨36, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨37, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨38, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨39, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨40, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨41, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨43, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨44, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨45, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨46, [(130,132),(132,134),(134,136),(136,138),(138,140),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨47, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(216,224),(224,232)]⟩,
  ⟨48, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160)]⟩,
  ⟨49, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨50, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨51, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨52, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨53, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨54, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨55, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨56, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨57, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨58, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨59, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨60, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨61, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨62, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨63, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨64, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨65, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨66, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨67, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨68, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨69, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨70, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨71, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨72, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨74, [(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,194),(232,236),(236,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨75, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨76, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨77, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨78, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨79, [(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨80, [(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨81, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨82, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨83, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(208,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨87, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,288)]⟩,
  ⟨89, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨90, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨91, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨92, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨93, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨94, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨95, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨96, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨97, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨98, [(220,224),(224,228),(228,232)]⟩,
  ⟨113, [(204,208),(208,212),(212,216)]⟩,
  ⟨114, [(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨115, [(194,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨116, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨117, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨118, [(190,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨119, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨120, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨121, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨122, [(186,188),(188,192),(192,224),(224,240),(240,248)]⟩,
  ⟨123, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨124, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨125, [(186,188),(188,192),(192,256)]⟩,
  ⟨126, [(188,192),(192,256)]⟩,
  ⟨127, [(190,192),(192,256),(256,260)]⟩,
  ⟨128, [(190,192),(192,256),(256,260)]⟩,
  ⟨129, [(192,256),(256,260)]⟩,
  ⟨130, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨131, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨133, [(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨134, [(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨136, [(204,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨143, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨144, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨145, [(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨146, [(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨147, [(240,244),(244,248),(248,252)]⟩,
  ⟨151, [(220,224),(224,228)]⟩,
  ⟨152, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨155, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨157, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨158, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨159, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨160, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨161, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨162, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨163, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨164, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨165, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨166, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨167, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨168, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨170, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨171, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨172, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨173, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨174, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨175, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨176, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨177, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨178, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨179, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨180, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨181, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨182, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨183, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨184, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨185, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨186, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨187, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨188, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(192,194),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨206, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨207, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨210, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨212, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨213, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨214, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨216, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨217, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨218, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨223, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨228, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨229, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨230, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨232, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨233, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨235, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨243, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨244, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨246, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨247, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨253, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨255, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 28 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨6, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨8, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨12, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨13, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨14, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨16, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨17, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨18, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨19, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨20, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨21, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨22, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨23, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨25, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨27, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨29, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨30, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨31, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨32, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨33, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨36, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨37, [(182,184),(184,186),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨38, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨39, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨40, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨42, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨43, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨44, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨45, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨46, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨47, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(220,224),(224,228),(228,232)]⟩,
  ⟨48, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨49, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨50, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨51, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨52, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨53, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨54, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨55, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨56, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨57, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨58, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨59, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨60, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨61, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨62, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨63, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨64, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨65, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨66, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨67, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨68, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨69, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨70, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨71, [(236,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨74, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨75, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨76, [(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨77, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨78, [(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨80, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨81, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨82, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨83, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨84, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨86, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨87, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(204,208),(208,224),(224,240),(240,256),(256,272),(272,280)]⟩,
  ⟨91, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨93, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨94, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨95, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨96, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨97, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨98, [(220,224),(224,228),(228,232)]⟩,
  ⟨105, [(182,184),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨106, [(180,182),(182,184),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨107, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨108, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨109, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨110, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨111, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨114, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨115, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨119, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨120, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(176,192),(192,256),(256,272)]⟩,
  ⟨127, [(176,192),(192,256),(256,272)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨135, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨140, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨141, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨142, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨143, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨144, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨145, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨146, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨147, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨148, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨151, [(220,224)]⟩,
  ⟨152, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨155, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨156, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨157, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨158, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨159, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨160, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨161, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨162, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨163, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨164, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨165, [(146,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨166, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨167, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨168, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨169, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨170, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨171, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨172, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨173, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨174, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨175, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨176, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨177, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨178, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨179, [(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨180, [(132,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨181, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨182, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨183, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨184, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨185, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨186, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨187, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(204,208),(208,216),(216,224),(224,232),(232,240)]⟩,
  ⟨205, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,256)]⟩,
  ⟨212, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256)]⟩,
  ⟨213, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨214, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨215, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨216, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨217, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨218, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨219, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨220, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨223, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨225, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨228, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨229, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨230, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨232, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨233, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨234, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨236, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨245, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224)]⟩,
  ⟨253, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨255, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 28 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨2, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨3, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨6, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨8, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨12, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨13, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨14, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨16, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨17, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨18, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨19, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨20, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨21, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨22, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨23, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨25, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨27, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨29, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨31, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨32, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨33, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨36, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨37, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨39, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨40, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨41, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨42, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨43, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨44, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨45, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨47, [(138,140),(140,142),(142,144),(144,146),(216,218),(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨48, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨49, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨50, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨51, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨52, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨53, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨54, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨55, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨56, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨57, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨58, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨59, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨60, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨61, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨62, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨63, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨64, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨65, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨66, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨67, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨68, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨69, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨70, [(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨71, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨73, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨74, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312)]⟩,
  ⟨75, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,312)]⟩,
  ⟨76, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨77, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨78, [(208,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨79, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨80, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨81, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨82, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨83, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨87, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨91, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨93, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨94, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨95, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨96, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨105, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨106, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨107, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨108, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨109, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨111, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨112, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨113, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨114, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨115, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨118, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨120, [(174,176),(176,184),(184,192),(192,256)]⟩,
  ⟨121, [(174,176),(176,184),(184,192),(192,256)]⟩,
  ⟨122, [(174,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨123, [(176,192),(192,256),(256,264)]⟩,
  ⟨124, [(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨125, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨128, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨129, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨132, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨133, [(190,192),(192,256),(256,264),(264,272)]⟩,
  ⟨134, [(192,256),(256,264),(264,272)]⟩,
  ⟨135, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨139, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨140, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨141, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨142, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨143, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨144, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨145, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨146, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨147, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨148, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨149, [(248,250),(250,252),(252,254)]⟩,
  ⟨151, [(218,220),(220,224),(224,226)]⟩,
  ⟨152, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨155, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨156, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨157, [(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨158, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨159, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨160, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨161, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨162, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨163, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨164, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨165, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,264)]⟩,
  ⟨166, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨167, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨168, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨169, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨170, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨171, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨172, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨173, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨174, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨175, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨176, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨177, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨178, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨179, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨180, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨181, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨182, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨183, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨184, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨185, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨186, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨202, [(220,222),(222,224),(224,226)]⟩,
  ⟨203, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨204, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,240),(240,242)]⟩,
  ⟨205, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨206, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨207, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨208, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨211, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256)]⟩,
  ⟨212, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨214, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨215, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨216, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨217, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨218, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨219, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨223, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨225, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨227, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨228, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨229, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨230, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨231, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨233, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨236, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨246, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨249, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨250, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨251, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,226)]⟩,
  ⟨253, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨255, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 28 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396)]⟩,
  ⟨2, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨3, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨5, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨6, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨9, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨10, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨11, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨12, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨14, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨16, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨17, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨18, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨19, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨20, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨21, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨22, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨23, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨25, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨27, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨29, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨32, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨33, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨36, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨37, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨39, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨40, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨41, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨43, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244),(244,246)]⟩,
  ⟨47, [(216,224),(224,228),(228,232),(232,234)]⟩,
  ⟨48, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152)]⟩,
  ⟨49, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨50, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨51, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨52, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨53, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨54, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨55, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨56, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨57, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨58, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨59, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨60, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨61, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨62, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨63, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨64, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨65, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨66, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180)]⟩,
  ⟨67, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨68, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨69, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308)]⟩,
  ⟨70, [(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨71, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨72, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312)]⟩,
  ⟨73, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨76, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨77, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨78, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨79, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨80, [(204,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨81, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨82, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨83, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨84, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨85, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨87, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨89, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨90, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨91, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨92, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨93, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨94, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨95, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨96, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨107, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨108, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨109, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨110, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨111, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨112, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨113, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨114, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨115, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨116, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨117, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨122, [(178,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨126, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨127, [(184,192),(192,256),(256,264)]⟩,
  ⟨128, [(186,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨129, [(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨131, [(190,192),(192,256),(256,264),(264,268)]⟩,
  ⟨132, [(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨133, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨140, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨141, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨142, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨143, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨144, [(218,220),(220,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨145, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨146, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨147, [(230,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨148, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨149, [(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨151, [(218,220),(220,224),(224,226)]⟩,
  ⟨152, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(196,198),(198,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨154, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨155, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨156, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨157, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨158, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨159, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨160, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨161, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨162, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨163, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨164, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨165, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨166, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨167, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨168, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨169, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨170, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨171, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨173, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨174, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨175, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨176, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨177, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨178, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨179, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨180, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨181, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨182, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨183, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨184, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨185, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194)]⟩,
  ⟨186, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨202, [(220,222),(222,224),(224,226)]⟩,
  ⟨203, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨204, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨205, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨206, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨207, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,258)]⟩,
  ⟨211, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨213, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨214, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨216, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨217, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨221, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨222, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨223, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨224, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨227, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨228, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨229, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨230, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨232, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨233, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨241, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨242, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨244, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨246, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨247, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨248, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨249, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨250, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨251, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨253, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨255, [(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 28 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨2, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨3, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨5, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨6, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨9, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨12, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨17, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨18, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨19, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨20, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨21, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨22, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨23, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨24, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨25, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨26, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨27, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨28, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨29, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨30, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨31, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨32, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨33, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨36, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨37, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨39, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨40, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨41, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨47, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨49, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152)]⟩,
  ⟨50, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨51, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨52, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨53, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨54, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨55, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨56, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨57, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨58, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨59, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180)]⟩,
  ⟨60, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180)]⟩,
  ⟨61, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨62, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨63, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨64, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨65, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨66, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨67, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨68, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨69, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨70, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨71, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,314),(314,316)]⟩,
  ⟨72, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨73, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨74, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨75, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨76, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨77, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨78, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨80, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨81, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨82, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨83, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨84, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨85, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨86, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨87, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨88, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨89, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨90, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨91, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨92, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨93, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨94, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨95, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨96, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238)]⟩,
  ⟨109, [(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨110, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨111, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨112, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,226)]⟩,
  ⟨113, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨114, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨115, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨116, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨117, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨118, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨119, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨120, [(184,188),(188,192),(192,224),(224,240),(240,248)]⟩,
  ⟨121, [(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨122, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨123, [(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨124, [(184,192),(192,256)]⟩,
  ⟨125, [(186,188),(188,192),(192,256),(256,258)]⟩,
  ⟨126, [(186,188),(188,192),(192,256),(256,260)]⟩,
  ⟨127, [(188,192),(192,256),(256,260)]⟩,
  ⟨128, [(190,192),(192,256),(256,260)]⟩,
  ⟨129, [(192,256),(256,260),(260,262)]⟩,
  ⟨130, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨131, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨133, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨142, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨143, [(218,220),(220,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨144, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨145, [(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨146, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨147, [(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨148, [(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨151, [(218,220),(220,224),(224,228)]⟩,
  ⟨152, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(196,198),(198,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨154, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨155, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242),(242,244),(244,246)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨157, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨158, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨159, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨160, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨161, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨162, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨163, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨164, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨165, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨166, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨167, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨168, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨169, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,258)]⟩,
  ⟨170, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨172, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨173, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨174, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨175, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨176, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨177, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨178, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨179, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨180, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨181, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨182, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨183, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨184, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨185, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨186, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨202, [(220,222),(222,224),(224,226),(226,228)]⟩,
  ⟨203, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨204, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨205, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨206, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨207, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨208, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨209, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨210, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨211, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨212, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨213, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨216, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨221, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨222, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨223, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨224, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨225, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨226, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨227, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨228, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨229, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨230, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨231, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨234, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨238, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨241, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨242, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨243, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨244, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨246, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨247, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨248, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨249, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨250, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨251, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨253, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨255, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 28 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((208:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 28 200 4 8 81920 86016 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 28 200 4 8 86016 90112 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 28 200 4 8 90112 94208 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 28 200 4 8 94208 98304 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : β ∈ Icc ((208:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 28 216 4 8 81920 86016 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 28 216 4 8 86016 90112 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 28 216 4 8 90112 94208 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 28| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 28 216 4 8 94208 98304 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
