import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
  ⟨0, [(208,224),(224,232),(232,236)]⟩,
  ⟨1, [(208,224),(224,240)]⟩,
  ⟨2, [(208,224),(224,240)]⟩,
  ⟨3, [(208,224),(224,240)]⟩,
  ⟨4, [(208,224),(224,240)]⟩,
  ⟨5, [(204,208),(208,224),(224,240)]⟩,
  ⟨6, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨7, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨8, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨9, [(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨10, [(184,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨11, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨12, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨13, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨14, [(176,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨15, [(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨16, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨17, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨18, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨19, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨20, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨21, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨22, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨23, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨24, [(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨26, [(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨27, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨28, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨29, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨31, [(200,204),(204,208),(208,224),(224,240),(240,244),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨32, [(204,208),(208,216),(216,224),(224,232),(232,236),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨33, [(212,216),(216,224),(224,232),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨34, [(220,224),(224,228),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨35, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨36, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨37, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨38, [(224,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨40, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨44, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨45, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨46, [(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨47, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨48, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨49, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨50, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨51, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨52, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨53, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨55, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨56, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨57, [(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨58, [(156,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨59, [(156,160),(160,192),(192,256),(256,320),(320,328),(328,332),(332,336)]⟩,
  ⟨60, [(152,160),(160,192),(192,256),(256,320),(320,328),(328,332)]⟩,
  ⟨61, [(152,160),(160,192),(192,256),(256,320),(320,328),(328,332)]⟩,
  ⟨62, [(148,152),(152,160),(160,192),(192,256),(256,320),(320,328)]⟩,
  ⟨63, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324)]⟩,
  ⟨64, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324)]⟩,
  ⟨65, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨66, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨68, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨69, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨70, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨71, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨72, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨73, [(134,136),(136,138),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨74, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨75, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨76, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨77, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨78, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨79, [(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨80, [(134,136),(136,138),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨81, [(134,136),(136,138),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨82, [(136,138),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(136,138),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(208,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨84, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(216,224),(224,232),(232,240)]⟩,
  ⟨85, [(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(220,224),(224,228),(228,232)]⟩,
  ⟨86, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨87, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨88, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨89, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨90, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨91, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨93, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨102, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨103, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨104, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨105, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨106, [(180,184),(184,192),(192,224),(224,240)]⟩,
  ⟨107, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(200,204),(204,208),(208,224),(224,228)]⟩,
  ⟨111, [(212,216),(216,220),(220,224)]⟩,
  ⟨140, [(224,228)]⟩,
  ⟨141, [(216,224),(224,232)]⟩,
  ⟨142, [(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨143, [(192,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨144, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨145, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨146, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨147, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨148, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨149, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨150, [(172,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨151, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨152, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨153, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨154, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨156, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨157, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨158, [(168,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨159, [(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨160, [(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨161, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨162, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨163, [(168,176),(176,192),(192,256),(256,288),(288,304)]⟩,
  ⟨164, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨165, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨166, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨167, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨168, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨169, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨170, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨171, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨172, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨173, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨174, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨175, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨176, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨177, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨178, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨179, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨180, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨181, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨182, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨183, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨184, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨185, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨186, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨187, [(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨188, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨189, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨190, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨191, [(212,216),(216,224),(224,228),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨192, [(204,208),(208,216),(216,224),(224,232),(232,236),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨193, [(196,200),(200,208),(208,224),(224,240),(240,244),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨194, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨195, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨196, [(180,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨197, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨198, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨199, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨200, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨201, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨202, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨203, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨204, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨205, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨206, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨207, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨208, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨209, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨210, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨211, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨212, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨213, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨214, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨215, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨216, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨217, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨220, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨222, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨223, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨225, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨226, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨228, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨229, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨232, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨237, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨238, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨239, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨240, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨241, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨242, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨243, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(224,228)]⟩,
  ⟨244, [(134,136),(136,138),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(220,224),(224,228)]⟩,
  ⟨245, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(220,224),(224,228)]⟩,
  ⟨246, [(156,160),(160,164),(164,168),(168,172),(172,176),(220,224),(224,228)]⟩,
  ⟨247, [(216,224),(224,228)]⟩,
  ⟨248, [(216,224),(224,232)]⟩,
  ⟨249, [(216,224),(224,232)]⟩,
  ⟨250, [(216,224),(224,232)]⟩,
  ⟨251, [(212,216),(216,224),(224,232)]⟩,
  ⟨252, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨253, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨254, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨255, [(212,216),(216,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 152 368 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨1, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨2, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨3, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨4, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨5, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨6, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨7, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨8, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨9, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨10, [(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨11, [(178,180),(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨14, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨15, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨16, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨17, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨18, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨19, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨20, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨21, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨23, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨24, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨26, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨27, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨28, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨29, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨30, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨31, [(200,204),(204,208),(208,224),(224,232),(232,240),(240,242),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨32, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨33, [(208,210),(210,212),(212,216),(216,224),(224,232),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨34, [(216,218),(218,220),(220,224),(224,228),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨35, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨36, [(246,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨37, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨38, [(226,228),(228,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨40, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨41, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨42, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨43, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨44, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨45, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨46, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨47, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨48, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨54, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨55, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨58, [(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨59, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨60, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨61, [(152,160),(160,192),(192,256),(256,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(150,152),(152,160),(160,192),(192,256),(256,320),(320,328),(328,332)]⟩,
  ⟨63, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨64, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324),(324,328)]⟩,
  ⟨65, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨69, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨72, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨73, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨74, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨75, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨78, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨79, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨80, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨81, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨83, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨84, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(214,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨85, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨86, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨87, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨88, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨89, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨90, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨91, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨92, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨93, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨94, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨97, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨98, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨100, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨101, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨102, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨103, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨106, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨107, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨140, [(222,224),(224,228),(228,230)]⟩,
  ⟨141, [(200,202),(202,204),(204,206),(206,208),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨142, [(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨143, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨144, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨145, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨146, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨147, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨148, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨149, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨150, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨151, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨152, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨153, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨154, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨155, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨156, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨157, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨158, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨159, [(172,176),(176,192),(192,256),(256,288),(288,292),(292,294)]⟩,
  ⟨160, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨161, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨162, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨163, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨164, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨165, [(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨166, [(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨167, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨168, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨169, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨170, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨171, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨172, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨173, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨174, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨175, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨176, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨177, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨178, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨179, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨180, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨181, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨182, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨183, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨184, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨185, [(220,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨186, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨187, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨188, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨189, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨190, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨191, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨192, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨193, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨194, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨195, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨196, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨197, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨198, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨199, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨200, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨201, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨202, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨203, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨204, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨205, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨206, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨207, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨208, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨209, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨210, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨211, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨212, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨213, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨214, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨215, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨216, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨217, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨219, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨220, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨221, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨222, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨223, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨224, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨225, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨226, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨228, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨229, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨235, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨236, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨238, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨239, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨240, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨241, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨242, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198)]⟩,
  ⟨243, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(220,224),(224,228),(228,230)]⟩,
  ⟨244, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨245, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨246, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(216,224),(224,232)]⟩,
  ⟨247, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(214,216),(216,224),(224,232)]⟩,
  ⟨248, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨249, [(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨250, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨252, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨253, [(208,224),(224,240)]⟩,
  ⟨254, [(208,224),(224,240)]⟩,
  ⟨255, [(206,208),(208,224),(224,240),(240,242)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 152 368 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨1, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨2, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨3, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨4, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨5, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨6, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨7, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨8, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨9, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨10, [(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨11, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨12, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨13, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨14, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨15, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨16, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨17, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨18, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨19, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨20, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨21, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨23, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨24, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(296,300),(300,304),(304,308)]⟩,
  ⟨25, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨27, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨28, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨29, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨30, [(194,196),(196,200),(200,208),(208,224),(224,240),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨31, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨32, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨33, [(208,210),(210,212),(212,216),(216,224),(224,232),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨34, [(216,220),(220,224),(224,228),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨35, [(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨36, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨37, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨38, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨39, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨40, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨42, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨48, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨49, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨50, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨61, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨62, [(152,160),(160,192),(192,256),(256,320),(320,336)]⟩,
  ⟨63, [(150,152),(152,160),(160,192),(192,256),(256,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨66, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324)]⟩,
  ⟨67, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨73, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨74, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨75, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨76, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨77, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨80, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨82, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(202,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨83, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨84, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(214,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨85, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨86, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨87, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨88, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨89, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨90, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨91, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨92, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨93, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨94, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨95, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨96, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨97, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨98, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨100, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨101, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨102, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨103, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨106, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨107, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨108, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨109, [(198,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨140, [(222,224),(224,228),(228,230),(230,232)]⟩,
  ⟨141, [(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨142, [(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨143, [(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,240),(240,244)]⟩,
  ⟨144, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨145, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨147, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨148, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨149, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,264)]⟩,
  ⟨150, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨151, [(180,182),(182,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨153, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨154, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨155, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨156, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨157, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288)]⟩,
  ⟨158, [(176,184),(184,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨159, [(176,184),(184,192),(192,256),(256,288),(288,296)]⟩,
  ⟨160, [(176,184),(184,192),(192,256),(256,288),(288,296)]⟩,
  ⟨161, [(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨162, [(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨163, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304)]⟩,
  ⟨164, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨165, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨166, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨167, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨168, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨169, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨170, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨171, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨172, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨173, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨174, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨175, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨176, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨177, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨178, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨179, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨180, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨181, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨182, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨183, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨184, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨185, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨186, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨187, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨188, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨189, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨190, [(222,224),(224,226),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨191, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨192, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨193, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨194, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨195, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨196, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨197, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨198, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨199, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨200, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨201, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨202, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨203, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨204, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨205, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨206, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨207, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨208, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨209, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨210, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨211, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨212, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨214, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨215, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨216, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨223, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨226, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨229, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨237, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨238, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨239, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨240, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨241, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨242, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(222,224),(224,228)]⟩,
  ⟨243, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨244, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(216,224),(224,232)]⟩,
  ⟨245, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨246, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨247, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨248, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨249, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨250, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨252, [(206,208),(208,224),(224,240)]⟩,
  ⟨253, [(206,208),(208,224),(224,240)]⟩,
  ⟨254, [(204,208),(208,224),(224,240)]⟩,
  ⟨255, [(204,208),(208,224),(224,240),(240,244)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 152 360 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(199,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨1, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨2, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨3, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨4, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨5, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨6, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨7, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨8, [(186,187),(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨9, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨10, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨11, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨12, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,258),(258,260)]⟩,
  ⟨13, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨14, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨15, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨16, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨17, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨18, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨19, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨20, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨21, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨22, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨23, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨24, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨25, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨26, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨27, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨28, [(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨29, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨30, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨31, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨32, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨33, [(206,207),(207,208),(208,212),(212,216),(216,224),(224,232),(232,233),(233,234),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨34, [(214,216),(216,220),(220,224),(224,228),(228,229),(229,230),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨35, [(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨36, [(251,252),(252,253),(253,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨37, [(244,245),(245,246),(246,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨38, [(234,235),(235,236),(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨39, [(225,226),(226,228),(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨40, [(219,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨41, [(215,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨42, [(210,211),(211,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨43, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨44, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨45, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨46, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨47, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨48, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨49, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨50, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨51, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨52, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨53, [(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(173,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨55, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354)]⟩,
  ⟨56, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨57, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨58, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨59, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨61, [(156,158),(158,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,342)]⟩,
  ⟨63, [(153,154),(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,338),(338,340)]⟩,
  ⟨64, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨65, [(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨66, [(149,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨67, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨68, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨72, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨73, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨74, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨75, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨78, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨79, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨80, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨81, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨82, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨83, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨84, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨85, [(217,218),(218,220),(220,224),(224,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨87, [(167,168),(168,169),(169,170)]⟩,
  ⟨88, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179)]⟩,
  ⟨89, [(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186)]⟩,
  ⟨90, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194)]⟩,
  ⟨91, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203)]⟩,
  ⟨92, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,207),(207,208),(208,209),(209,210)]⟩,
  ⟨93, [(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214),(214,215)]⟩,
  ⟨94, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,218)]⟩,
  ⟨95, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,221)]⟩,
  ⟨96, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨97, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,225)]⟩,
  ⟨98, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨99, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨100, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨101, [(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨102, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨103, [(183,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,225)]⟩,
  ⟨104, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨105, [(192,193),(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨106, [(201,202),(202,203),(203,204),(204,205),(205,206),(206,208),(208,210),(210,211),(211,212),(212,213)]⟩,
  ⟨140, [(222,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨141, [(217,218),(218,220),(220,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨142, [(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,240),(240,242),(242,243),(243,244)]⟩,
  ⟨143, [(195,196),(196,197),(197,198),(198,199),(199,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨144, [(191,192),(192,193),(193,194),(194,195),(195,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨145, [(189,190),(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨146, [(188,189),(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨147, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨148, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨149, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨150, [(183,184),(184,185),(185,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨151, [(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨152, [(182,183),(183,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨153, [(181,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨154, [(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨155, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨156, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨157, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,290),(290,292)]⟩,
  ⟨158, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨159, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,296)]⟩,
  ⟨160, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,288),(288,296),(296,298),(298,300)]⟩,
  ⟨161, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨162, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨163, [(182,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨164, [(183,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨165, [(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨166, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨167, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨168, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨169, [(189,190),(190,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨170, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨171, [(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨172, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨173, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨174, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨175, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨176, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨177, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨178, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨179, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨180, [(211,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨181, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨182, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨183, [(220,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨184, [(224,226),(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨185, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨186, [(237,238),(238,239),(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330)]⟩,
  ⟨187, [(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨188, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨189, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨190, [(220,221),(221,222),(222,224),(224,226),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨191, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,233),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨192, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨193, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨194, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨195, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨196, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨197, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨198, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨199, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨200, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨201, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨202, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨203, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨204, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨205, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨206, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨207, [(126,127),(127,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨208, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨209, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨210, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294)]⟩,
  ⟨211, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨212, [(110,111),(111,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨213, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨214, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨215, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨216, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨218, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨219, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨220, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨221, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨222, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨223, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨225, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨226, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨229, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨231, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨232, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨233, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨234, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨235, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨237, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨238, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨239, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212),(212,213)]⟩,
  ⟨240, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨241, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201),(201,202)]⟩,
  ⟨242, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(198,199),(221,222),(222,224),(224,228),(228,229),(229,230)]⟩,
  ⟨243, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194),(194,195),(218,220),(220,224),(224,228),(228,232),(232,233),(233,234)]⟩,
  ⟨244, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,191),(191,192),(215,216),(216,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨245, [(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,187),(187,188),(214,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨246, [(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,183),(183,184),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨247, [(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,177),(177,178),(178,179),(210,211),(211,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨248, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,173),(173,174),(174,175),(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨249, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(207,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨250, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(162,163),(206,208),(208,224),(224,240),(240,241)]⟩,
  ⟨251, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(205,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨252, [(204,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨253, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨254, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨255, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 152 360 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨1, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨2, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨3, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨4, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨5, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨6, [(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨7, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨8, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨9, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,258),(258,260)]⟩,
  ⟨10, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨11, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨12, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨13, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨14, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨17, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨18, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨20, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨21, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨22, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨23, [(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨24, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,268),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨27, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨28, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨29, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨30, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨31, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,242),(260,262),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨32, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(258,260),(260,262),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨33, [(206,208),(208,212),(212,216),(216,224),(224,232),(258,260),(260,262),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨34, [(214,216),(216,220),(220,224),(224,228),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨35, [(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨36, [(250,252),(252,256),(256,260),(260,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨37, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨38, [(228,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨39, [(220,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨40, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨42, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨43, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨44, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨51, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨52, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨60, [(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨61, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨62, [(152,160),(160,192),(192,256),(256,320),(320,336)]⟩,
  ⟨63, [(150,152),(152,160),(160,192),(192,256),(256,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨66, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324)]⟩,
  ⟨67, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨73, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨74, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨75, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨76, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280)]⟩,
  ⟨78, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,272),(272,276)]⟩,
  ⟨79, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨80, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨82, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨83, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(210,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨84, [(164,166),(166,168),(214,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨85, [(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨86, [(164,166),(166,168),(168,170)]⟩,
  ⟨87, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨88, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨89, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨90, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨91, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨92, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨93, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨94, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨95, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨96, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨97, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨98, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨99, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨100, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨101, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨102, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨103, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨104, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨105, [(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨140, [(198,200),(200,202),(202,204),(204,206),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨141, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨142, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨143, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨144, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨145, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨146, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨147, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨148, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨149, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨150, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨151, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨152, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨153, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨154, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨155, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨156, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨157, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨158, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨159, [(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨160, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨161, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨162, [(172,176),(176,192),(192,256),(256,288),(288,304)]⟩,
  ⟨163, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨164, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨165, [(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨166, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨167, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨168, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨169, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨170, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨171, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨172, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨173, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨174, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨175, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨176, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨177, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨178, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨179, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨180, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨181, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨182, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨183, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨184, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨185, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨186, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨187, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨188, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨189, [(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨190, [(222,224),(224,226),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨191, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨192, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨193, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨194, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨195, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨196, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨197, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨198, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨199, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨200, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨201, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨202, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨203, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨204, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨205, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨206, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨207, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨208, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨209, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨211, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨214, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨218, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨219, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨220, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨222, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨223, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨224, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨225, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨226, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨229, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨235, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨236, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨237, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨238, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨239, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨240, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨241, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198)]⟩,
  ⟨242, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(222,224),(224,226)]⟩,
  ⟨243, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(220,224),(224,228),(228,230)]⟩,
  ⟨244, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨245, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(216,224),(224,232)]⟩,
  ⟨246, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨247, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨248, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨249, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨250, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨251, [(208,224),(224,240)]⟩,
  ⟨252, [(208,224),(224,240),(240,242)]⟩,
  ⟨253, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨254, [(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨255, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 152 376 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(198,199),(199,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨1, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨2, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨3, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨4, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨5, [(186,187),(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨6, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨7, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,256),(256,257)]⟩,
  ⟨8, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,258),(258,259)]⟩,
  ⟨9, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,258),(258,260),(260,261)]⟩,
  ⟨10, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨11, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨12, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨13, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨14, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨15, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨16, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨17, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨18, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨19, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276)]⟩,
  ⟨20, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(291,292),(292,293),(293,294),(294,295)]⟩,
  ⟨21, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨22, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨23, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨24, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨25, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262),(262,263),(263,264),(264,265),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨26, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260),(260,261),(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨27, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨28, [(183,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨29, [(186,187),(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨30, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245),(245,246),(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨31, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,232),(232,240),(240,241),(241,242),(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨32, [(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(264,265),(265,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨33, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(263,264),(264,265),(265,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨34, [(213,214),(214,216),(216,220),(220,224),(224,228),(228,229),(229,230),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨35, [(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨36, [(250,251),(251,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨37, [(243,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨38, [(232,233),(233,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨39, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨40, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨41, [(213,214),(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨42, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨43, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨45, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨46, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨47, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨48, [(189,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨49, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨50, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨51, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨52, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨53, [(175,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨54, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨55, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354)]⟩,
  ⟨56, [(167,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨57, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨59, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨61, [(156,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,342)]⟩,
  ⟨63, [(153,154),(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,338),(338,340)]⟩,
  ⟨64, [(152,156),(156,160),(160,192),(192,256),(256,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(150,151),(151,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨66, [(149,150),(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨67, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨68, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,322),(322,324)]⟩,
  ⟨69, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨73, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨76, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,291),(291,292)]⟩,
  ⟨77, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨78, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,281),(281,282)]⟩,
  ⟨79, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨80, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨81, [(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨82, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨83, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨84, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨85, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨92, [(188,189)]⟩,
  ⟨93, [(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201)]⟩,
  ⟨94, [(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206)]⟩,
  ⟨95, [(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,209),(209,210),(210,211)]⟩,
  ⟨96, [(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213)]⟩,
  ⟨97, [(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨98, [(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214),(214,215)]⟩,
  ⟨99, [(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨100, [(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,209),(209,210),(210,211),(211,212)]⟩,
  ⟨140, [(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(220,224),(224,228),(228,232),(232,234),(234,235)]⟩,
  ⟨141, [(193,194),(194,195),(195,196),(196,197),(197,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,209),(209,210),(210,211),(211,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨142, [(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,245)]⟩,
  ⟨143, [(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250)]⟩,
  ⟨144, [(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨145, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨146, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,261)]⟩,
  ⟨147, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265)]⟩,
  ⟨148, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨149, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨150, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,274),(274,275)]⟩,
  ⟨151, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨152, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,281)]⟩,
  ⟨153, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨154, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨155, [(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,289),(289,290)]⟩,
  ⟨156, [(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨157, [(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,295)]⟩,
  ⟨158, [(175,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨159, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨160, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨161, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨162, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,306),(306,308)]⟩,
  ⟨163, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨164, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨165, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨166, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨167, [(183,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨168, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨169, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨170, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨171, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨172, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨173, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨174, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨175, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨176, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨177, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨178, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨179, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨180, [(211,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨181, [(213,214),(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨182, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨183, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨184, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨185, [(229,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨186, [(237,238),(238,239),(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨187, [(246,247),(247,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨188, [(254,255),(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨189, [(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨190, [(220,221),(221,222),(222,224),(224,226),(265,266),(266,267),(267,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨191, [(205,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,233),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨192, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨193, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨194, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244),(244,245),(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨195, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨196, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254),(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨197, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨198, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨199, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨200, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨201, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨202, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨203, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨204, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨205, [(135,136),(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨206, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,295)]⟩,
  ⟨207, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,295)]⟩,
  ⟨208, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,293),(293,294),(294,295)]⟩,
  ⟨209, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,293),(293,294)]⟩,
  ⟨210, [(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨211, [(114,115),(115,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292)]⟩,
  ⟨212, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨213, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨214, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨215, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,283),(283,284)]⟩,
  ⟨216, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,281),(281,282)]⟩,
  ⟨217, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨218, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,277)]⟩,
  ⟨219, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,275)]⟩,
  ⟨220, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨221, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨222, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨223, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,265),(265,266)]⟩,
  ⟨224, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨225, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨226, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨227, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨228, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨229, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨230, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨231, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨233, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨234, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨235, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,233)]⟩,
  ⟨236, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨237, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨238, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,217),(217,218)]⟩,
  ⟨239, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210)]⟩,
  ⟨240, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204)]⟩,
  ⟨241, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(198,199)]⟩,
  ⟨242, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194),(221,222),(222,224),(224,226),(226,228),(228,229)]⟩,
  ⟨243, [(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,189),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨244, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,183),(183,184),(184,185),(216,224),(224,232),(232,233)]⟩,
  ⟨245, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨246, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,173),(173,174),(174,175),(175,176),(213,214),(214,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨247, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(211,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨248, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(162,163),(210,212),(212,216),(216,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨249, [(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨250, [(207,208),(208,224),(224,240),(240,241)]⟩,
  ⟨251, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨252, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨253, [(203,204),(204,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨254, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨255, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 152 376 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨1, [(156,158),(158,160),(160,162),(162,164),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨2, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨3, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨4, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨5, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256)]⟩,
  ⟨6, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨7, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨8, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨9, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨10, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨11, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨12, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨14, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨15, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨16, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨17, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨18, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨19, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨20, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨21, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨22, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨23, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨25, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨26, [(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨27, [(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨28, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨29, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨30, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨31, [(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨32, [(204,208),(208,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨33, [(208,212),(212,216),(216,224),(224,232),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨34, [(216,220),(220,224),(224,228),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨35, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨36, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨37, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨38, [(220,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨39, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨40, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨41, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨42, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨43, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨44, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨45, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨46, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨47, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨48, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨51, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨52, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨53, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨55, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨56, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨57, [(158,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨58, [(156,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨59, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,328),(328,332),(332,336)]⟩,
  ⟨60, [(152,160),(160,192),(192,256),(256,320),(320,328),(328,332)]⟩,
  ⟨61, [(150,152),(152,160),(160,192),(192,256),(256,320),(320,328)]⟩,
  ⟨62, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨63, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324)]⟩,
  ⟨64, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨65, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨66, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨68, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨69, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨70, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨71, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨72, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨73, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨74, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨75, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨76, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨77, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨78, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨79, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,264)]⟩,
  ⟨80, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨81, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨82, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨84, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨85, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(220,224),(224,228),(228,232)]⟩,
  ⟨86, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨87, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨88, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨89, [(158,160),(160,162),(162,164),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨90, [(160,162),(162,164),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨91, [(162,164),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨92, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨93, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨94, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨95, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨96, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨97, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨98, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨99, [(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨100, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨101, [(196,200),(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨102, [(208,212),(212,216)]⟩,
  ⟨130, [(216,224),(224,228)]⟩,
  ⟨131, [(212,216),(216,224),(224,232)]⟩,
  ⟨132, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨133, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨134, [(204,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨135, [(200,204),(204,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨136, [(200,204)]⟩,
  ⟨137, [(192,196),(196,200),(200,204)]⟩,
  ⟨138, [(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨139, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨140, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(216,224),(224,232)]⟩,
  ⟨141, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨142, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨143, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨144, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨145, [(162,164),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(160,162),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,256)]⟩,
  ⟨147, [(160,162),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨148, [(160,162),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨149, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨150, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨151, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨152, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨153, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨154, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨155, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨156, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨158, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨159, [(158,160),(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨160, [(158,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨161, [(160,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨162, [(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨163, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨164, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨165, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨166, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨167, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨168, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨169, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨170, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨171, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨172, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨173, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨174, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨175, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨176, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨177, [(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨178, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨179, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨180, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨181, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨182, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨183, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨184, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨185, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨186, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨187, [(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨188, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨189, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨190, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨191, [(212,216),(216,224),(224,228),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨192, [(204,208),(208,216),(216,224),(224,232),(232,236),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨193, [(196,200),(200,208),(208,224),(224,240),(240,244),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨194, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨195, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨196, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨197, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨198, [(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨199, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨200, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨201, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨202, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨203, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨204, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨205, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨206, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨207, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨208, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨209, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨210, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨211, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨212, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨217, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨218, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨219, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨220, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨222, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨223, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨224, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨225, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨231, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨232, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨233, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨234, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨235, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨236, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨237, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨238, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨239, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨240, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨241, [(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨244, [(220,224),(224,228)]⟩,
  ⟨245, [(220,224),(224,228)]⟩,
  ⟨246, [(220,224),(224,228)]⟩,
  ⟨247, [(220,224),(224,232)]⟩,
  ⟨248, [(216,224),(224,232)]⟩,
  ⟨249, [(216,224),(224,232)]⟩,
  ⟨250, [(216,224),(224,232)]⟩,
  ⟨251, [(216,224),(224,232),(232,236)]⟩,
  ⟨252, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨253, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨254, [(212,216),(216,224),(224,240)]⟩,
  ⟨255, [(208,224),(224,240),(240,244)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 152 400 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(144,145),(145,146),(146,147),(147,148),(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨1, [(143,144),(144,145),(145,146),(146,147),(147,148),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨2, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨3, [(142,143),(143,144),(144,145),(145,146),(146,147),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨4, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨5, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨6, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨7, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨8, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨9, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨10, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨11, [(146,147),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨12, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨14, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨15, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨16, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨17, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨18, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨19, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨20, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨21, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨23, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨24, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨26, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨27, [(182,184),(184,188),(188,192),(192,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨28, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨29, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨30, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨31, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨32, [(202,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240),(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨33, [(208,212),(212,216),(216,224),(224,232),(232,234),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨34, [(216,220),(220,224),(224,228),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨35, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨36, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨37, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨38, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨39, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨40, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨41, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨42, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨43, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨44, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨45, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨46, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨47, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨48, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨49, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨51, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨52, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨53, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨55, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨56, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,342)]⟩,
  ⟨58, [(160,192),(192,256),(256,320),(320,336),(336,340),(340,342)]⟩,
  ⟨59, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,338),(338,340)]⟩,
  ⟨60, [(156,160),(160,192),(192,256),(256,320),(320,328),(328,336),(336,338)]⟩,
  ⟨61, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,328),(328,332),(332,334)]⟩,
  ⟨62, [(152,160),(160,192),(192,256),(256,320),(320,328),(328,332)]⟩,
  ⟨63, [(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨64, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324),(324,326)]⟩,
  ⟨65, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨69, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨70, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨71, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨72, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨73, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨74, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨75, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨76, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨77, [(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨78, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨79, [(145,146),(146,147),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨80, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨81, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨82, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(206,208),(208,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨83, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨84, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨85, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨91, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨92, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨93, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨94, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨95, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨96, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨97, [(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨98, [(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨132, [(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨133, [(210,212),(212,214),(214,216),(216,224),(224,228)]⟩,
  ⟨134, [(208,210),(210,212),(212,216),(216,224),(224,226)]⟩,
  ⟨135, [(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,220),(220,224)]⟩,
  ⟨136, [(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨137, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨138, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨139, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨140, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,232),(232,234)]⟩,
  ⟨141, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨142, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨143, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨144, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨145, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨146, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨147, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨148, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨149, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨150, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨151, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨152, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨153, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨154, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨155, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨156, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,290),(290,292)]⟩,
  ⟨157, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,292),(292,294)]⟩,
  ⟨158, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨159, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨160, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨161, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨162, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨163, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨164, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨165, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨166, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨167, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨168, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨169, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨170, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨171, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨172, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨173, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨174, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨175, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨176, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨177, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨178, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨179, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨180, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨181, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨182, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨183, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨184, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨185, [(220,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨186, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨187, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨188, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨189, [(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨190, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨191, [(210,212),(212,216),(216,224),(224,228),(228,230),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨192, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨193, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨194, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨195, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨196, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨197, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨198, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨199, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨200, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨201, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨202, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨203, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨204, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨205, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨206, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨207, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨208, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨209, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨210, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨211, [(128,129),(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨212, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨213, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨215, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨216, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨217, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨218, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨219, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨221, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨222, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨223, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨224, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨225, [(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨226, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨227, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨229, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨230, [(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨232, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨233, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨234, [(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨235, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨237, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨238, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨239, [(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨240, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨241, [(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨242, [(143,144),(144,145),(145,146),(146,147),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨243, [(222,224),(224,226)]⟩,
  ⟨244, [(220,224),(224,228)]⟩,
  ⟨245, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨246, [(216,224),(224,232)]⟩,
  ⟨247, [(216,224),(224,232)]⟩,
  ⟨248, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨249, [(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨250, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨252, [(210,212),(212,216),(216,224),(224,240)]⟩,
  ⟨253, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,242)]⟩,
  ⟨254, [(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨255, [(206,208),(208,224),(224,240),(240,244),(244,246)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 152 400 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨1, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨2, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨3, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨4, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨5, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨6, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨7, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨8, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨9, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨10, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨11, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨12, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨13, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨14, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨15, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨16, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨17, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨18, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨19, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨20, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨21, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨22, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨23, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨27, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨28, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨29, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨30, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨31, [(196,200),(200,208),(208,224),(224,240),(240,242),(242,244),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨32, [(200,202),(202,204),(204,208),(208,224),(224,232),(232,236),(236,238),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨33, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨34, [(214,216),(216,220),(220,224),(224,228),(254,256),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨35, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨36, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨37, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨38, [(228,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨39, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨40, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨41, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨42, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨43, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨44, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨52, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨53, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨61, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨62, [(152,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨63, [(150,152),(152,160),(160,192),(192,256),(256,320),(320,328),(328,332)]⟩,
  ⟨64, [(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨66, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨68, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨74, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨75, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨76, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨77, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨78, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨79, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨80, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨82, [(166,168),(168,170),(170,172),(172,174),(174,176),(206,208),(208,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨83, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨84, [(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨85, [(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨92, [(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨93, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨94, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨95, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨96, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨97, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨98, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨99, [(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨139, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨140, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(216,218),(218,220),(220,224),(224,232),(232,234)]⟩,
  ⟨141, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨142, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨143, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨144, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨145, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨146, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨147, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨148, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨149, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨150, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨151, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨152, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨153, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨154, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨155, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,290)]⟩,
  ⟨156, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨157, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨158, [(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨159, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨160, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨161, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304)]⟩,
  ⟨162, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨163, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨164, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨165, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨166, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨167, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨168, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨169, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨170, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨171, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨172, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨173, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨174, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨175, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨176, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨177, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨178, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨179, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨180, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨181, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨182, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨183, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨184, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨185, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨186, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨187, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨188, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨189, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨190, [(222,224),(224,226),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨191, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨192, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨193, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨194, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨195, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨196, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨197, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨198, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨199, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨200, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨201, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨202, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨203, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨204, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨205, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨206, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨207, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294)]⟩,
  ⟨208, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨209, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨211, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨212, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨213, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨215, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨216, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨217, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨218, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨219, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨222, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨223, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨224, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨226, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨227, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨228, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨229, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨230, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨231, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨232, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨235, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨237, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨238, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨239, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨240, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨241, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨242, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(222,224)]⟩,
  ⟨243, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(220,224),(224,228)]⟩,
  ⟨244, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨245, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(216,224),(224,232)]⟩,
  ⟨246, [(214,216),(216,224),(224,232)]⟩,
  ⟨247, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨248, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨249, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨250, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨251, [(208,212),(212,216),(216,224),(224,240)]⟩,
  ⟨252, [(208,224),(224,240),(240,242)]⟩,
  ⟨253, [(206,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨254, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨255, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 152 392 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨1, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨2, [(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(186,187),(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨3, [(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨4, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨5, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,258),(258,259)]⟩,
  ⟨6, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,261)]⟩,
  ⟨7, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨8, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨9, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨10, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨11, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨12, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨13, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨14, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨15, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨16, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨17, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨18, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨19, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨20, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨21, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨23, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨24, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨25, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨26, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨27, [(178,179),(179,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,263),(263,264),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨28, [(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260),(260,261),(261,262),(262,263),(263,264),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨29, [(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252),(252,253),(253,254),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨30, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248),(263,264),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨31, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243),(262,263),(263,264),(266,268),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨32, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,239),(261,262),(262,263),(263,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨33, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨34, [(213,214),(214,216),(216,220),(220,224),(224,228),(228,229),(229,230),(259,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨35, [(255,256),(256,257),(257,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨36, [(250,251),(251,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨37, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨38, [(231,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨39, [(223,224),(224,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨40, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨41, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨42, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨43, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨44, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨45, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨46, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨47, [(191,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨48, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨49, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨50, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨51, [(179,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨52, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨53, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨54, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨56, [(167,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨57, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨59, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(159,160),(160,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨61, [(157,158),(158,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(155,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,342)]⟩,
  ⟨63, [(153,154),(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,338)]⟩,
  ⟨64, [(152,153),(153,154),(154,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨67, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨68, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨69, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨71, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨72, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨73, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨75, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨76, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨77, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨80, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨81, [(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨82, [(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨83, [(211,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨84, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨85, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨139, [(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210)]⟩,
  ⟨140, [(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,211),(211,212),(212,213),(213,214),(214,215),(216,217),(217,218),(218,220),(220,224),(224,232),(232,234),(234,236)]⟩,
  ⟨141, [(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨142, [(179,180),(180,181),(181,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨143, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨144, [(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨145, [(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨146, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,263)]⟩,
  ⟨147, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨148, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨149, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨150, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨151, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨152, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨153, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨154, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨155, [(170,171),(171,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,290),(290,292)]⟩,
  ⟨156, [(171,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨157, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨158, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,298),(298,300)]⟩,
  ⟨159, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨160, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨161, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,304),(304,306)]⟩,
  ⟨162, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨163, [(175,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨164, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨165, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨166, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨167, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨168, [(183,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨169, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨170, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨171, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨172, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨173, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨174, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨175, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨176, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨177, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨178, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨179, [(207,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨180, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨181, [(213,214),(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨182, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨183, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨184, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨185, [(229,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨186, [(237,238),(238,239),(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨187, [(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330)]⟩,
  ⟨188, [(254,255),(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨189, [(260,261),(261,262),(262,263),(263,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨190, [(220,221),(221,222),(222,224),(224,226),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨191, [(205,206),(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,233),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨192, [(197,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨193, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨194, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244),(244,245),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨195, [(178,179),(179,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨196, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨197, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨198, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262),(262,263),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨199, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨200, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨201, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨202, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨203, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨204, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨205, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨206, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨207, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨208, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨209, [(122,123),(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨210, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨211, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨212, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨213, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨214, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨215, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨216, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨217, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨218, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨219, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨221, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨222, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨223, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨224, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨225, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨226, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨227, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨228, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨229, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨230, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨231, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨232, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨233, [(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,233)]⟩,
  ⟨235, [(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨237, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨238, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,213)]⟩,
  ⟨239, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,207)]⟩,
  ⟨240, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,199),(199,200)]⟩,
  ⟨241, [(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194)]⟩,
  ⟨242, [(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,187),(187,188),(221,222),(222,224),(224,226),(226,227),(227,228)]⟩,
  ⟨243, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,181),(181,182),(182,183),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨244, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(216,224),(224,228),(228,230),(230,231)]⟩,
  ⟨245, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(215,216),(216,224),(224,232),(232,233)]⟩,
  ⟨246, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(213,214),(214,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨247, [(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨248, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨249, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨250, [(207,208),(208,224),(224,240),(240,241)]⟩,
  ⟨251, [(206,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨252, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨253, [(203,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨254, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨255, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 152 392 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups10 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨1, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨2, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256)]⟩,
  ⟨3, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨4, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨5, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨6, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨7, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨8, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨9, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨10, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨11, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨12, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨13, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨14, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨15, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨16, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨17, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨18, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨19, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨20, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨21, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨22, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨23, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨24, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨25, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨26, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨28, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨29, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨30, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨31, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨32, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨33, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨34, [(214,216),(216,220),(220,224),(224,228),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨35, [(252,254),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨36, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨37, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨38, [(226,228),(228,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨39, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨40, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨41, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨42, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨43, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨44, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨52, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨53, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨61, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨62, [(154,156),(156,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨63, [(152,160),(160,192),(192,256),(256,320),(320,328),(328,332)]⟩,
  ⟨64, [(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨65, [(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,324),(324,328)]⟩,
  ⟨66, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨70, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨72, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨73, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨74, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨75, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨76, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨78, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨79, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨81, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨83, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨84, [(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨85, [(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨130, [(214,216),(216,224),(224,228),(228,230)]⟩,
  ⟨131, [(208,210),(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨132, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨133, [(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨134, [(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨135, [(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,220),(220,224),(224,226)]⟩,
  ⟨136, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨137, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨138, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨139, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨140, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨141, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨142, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨143, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨144, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨145, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨146, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨147, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨148, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨149, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272)]⟩,
  ⟨150, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨151, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨152, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨153, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨154, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨155, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨156, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨158, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨159, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨160, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,304)]⟩,
  ⟨161, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨162, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨163, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨164, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨165, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨166, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨167, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨168, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨169, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨170, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨171, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨172, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨173, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨174, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨175, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨176, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨177, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨178, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨179, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨180, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨181, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨182, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨183, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨184, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨185, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨186, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨187, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨188, [(252,254),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨189, [(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨190, [(222,224),(224,226),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨191, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨192, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨193, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨194, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨195, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨196, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨197, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨198, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨199, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨200, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨201, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨202, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨203, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨204, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨205, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨206, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨207, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨212, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨213, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨214, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨217, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨220, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨221, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨222, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨223, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨224, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨225, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨227, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨228, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨229, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨230, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨232, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨233, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨234, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨235, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨237, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨238, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨239, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨240, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨241, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨242, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨243, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(220,224),(224,228)]⟩,
  ⟨244, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨245, [(216,224),(224,232)]⟩,
  ⟨246, [(216,224),(224,232),(232,234)]⟩,
  ⟨247, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨248, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨249, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨250, [(208,210),(210,212),(212,216),(216,224),(224,240)]⟩,
  ⟨251, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨252, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨253, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨254, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨255, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds10 : cellGroups10.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 152 408 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted10 : bandsSorted (flattenGroups cellGroups10) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount10 : 25992 ≤ countBands (flattenGroups cellGroups10) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups11 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨1, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨2, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨3, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,258),(258,260)]⟩,
  ⟨4, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨5, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨6, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨7, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨8, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨9, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨10, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨11, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨12, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨13, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨14, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨15, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨16, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨17, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨18, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨19, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨20, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨21, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨22, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨23, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨24, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨25, [(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨26, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨28, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨29, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,254),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨30, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨31, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨32, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨33, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨34, [(214,216),(216,220),(220,224),(224,228),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨35, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨36, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨37, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356)]⟩,
  ⟨38, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨39, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨40, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨41, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨42, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨43, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨44, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨45, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨46, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨48, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨49, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨50, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨51, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨56, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(160,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨61, [(158,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨62, [(156,160),(160,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨63, [(156,160),(160,192),(192,256),(256,320),(320,328),(328,336)]⟩,
  ⟨64, [(154,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨65, [(154,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,324),(324,328)]⟩,
  ⟨67, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨69, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨71, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨72, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨73, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨75, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨76, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨78, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨79, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨82, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨83, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨84, [(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨85, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨132, [(216,218),(218,220),(220,224)]⟩,
  ⟨133, [(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨134, [(210,212),(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨138, [(194,196),(196,198)]⟩,
  ⟨139, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨140, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨141, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨142, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨143, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨144, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨145, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨146, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨147, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨148, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨149, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨150, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨151, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨152, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨153, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨154, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,290)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨156, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨157, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨158, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨159, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨160, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,306)]⟩,
  ⟨161, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨162, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨163, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨164, [(174,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨165, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨166, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨167, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨168, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨169, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨170, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨171, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨172, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨173, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨174, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨175, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨176, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨177, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨178, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨179, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨180, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨181, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨182, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨183, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨184, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨185, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨186, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨187, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨188, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨189, [(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨190, [(222,224),(224,226),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨191, [(208,210),(210,212),(212,216),(216,224),(224,232),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨192, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨193, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨194, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨195, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨196, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨197, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨198, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨199, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262)]⟩,
  ⟨200, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨201, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨202, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨203, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨204, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨205, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨206, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨207, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨208, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨209, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨210, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨211, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨212, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨213, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨214, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨215, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨216, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨219, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨220, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨222, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨223, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨224, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨225, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨226, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨228, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨230, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨231, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨232, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨233, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨234, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨235, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨236, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨237, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨238, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨239, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨240, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨241, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨242, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(222,224),(224,226),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨243, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(220,224),(224,228),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨244, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(218,220),(220,224),(224,228),(228,230),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨245, [(216,224),(224,232),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨246, [(214,216),(216,224),(224,232),(232,234),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨247, [(212,216),(216,224),(224,232),(232,236),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨248, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨249, [(210,212),(212,216),(216,224),(224,240),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨250, [(208,224),(224,240),(240,242),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨251, [(206,208),(208,224),(224,240),(240,244),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨252, [(204,208),(208,224),(224,240),(240,244),(244,246),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨253, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨254, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨255, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds11 : cellGroups11.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 152 408 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted11 : bandsSorted (flattenGroups cellGroups11) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount11 : 25992 ≤ countBands (flattenGroups cellGroups11) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((384:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((352:ℝ)*(Real.pi/512)) ((384:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 368| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 152 368 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 368| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 152 368 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : β ≤ ((368:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((352:ℝ)*(Real.pi/512)) ((368:ℝ)*(Real.pi/512)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : f ≤ ((57344:ℝ)/65536)
        · have hL3 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut3⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 360| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL2.1,hL2.2]
          have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 152 360 8 8 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
        · have hR3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 360| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL2.1,hL2.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 152 360 8 8 57344 65536 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : β ∈ Icc ((368:ℝ)*(Real.pi/512)) ((384:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : f ≤ ((57344:ℝ)/65536)
        · have hL3 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut3⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 376| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 152 376 8 8 49152 57344 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 376| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 152 376 8 8 57344 65536 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
  · have hR0 : β ∈ Icc ((384:ℝ)*(Real.pi/512)) ((416:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 400| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 152 400 8 16 32768 40960 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 400| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 152 400 8 16 40960 49152 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : β ≤ ((400:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((384:ℝ)*(Real.pi/512)) ((400:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : f ≤ ((57344:ℝ)/65536)
        · have hL3 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut3⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 392| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL2.1,hL2.2]
          have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 152 392 8 8 49152 57344 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
        · have hR3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 392| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL2.1,hL2.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 152 392 8 8 57344 65536 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
      · have hR2 : β ∈ Icc ((400:ℝ)*(Real.pi/512)) ((416:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : f ≤ ((57344:ℝ)/65536)
        · have hL3 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut3⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 408| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 152 408 8 8 49152 57344 α β f A B F cellGroups10 cellBounds10 cellSorted10 cellCount10
        · have hR3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have A : |α-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 408| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 152 408 8 8 57344 65536 α β f A B F cellGroups11 cellBounds11 cellSorted11 cellCount11
