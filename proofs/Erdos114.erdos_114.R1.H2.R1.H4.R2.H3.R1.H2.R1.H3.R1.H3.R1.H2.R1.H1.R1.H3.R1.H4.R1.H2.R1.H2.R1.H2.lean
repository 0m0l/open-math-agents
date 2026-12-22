import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
  ⟨0, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨1, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨2, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨3, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨4, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨5, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨7, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨8, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨9, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨10, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨11, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨13, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨14, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨17, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨18, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨19, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨20, [(188,190),(190,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨21, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨24, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨28, [(208,224),(224,240)]⟩,
  ⟨29, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨30, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(220,224),(224,228)]⟩,
  ⟨33, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨35, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨36, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨37, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨38, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨39, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨40, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨44, [(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨45, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨46, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨47, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨58, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨59, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨66, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨70, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨72, [(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨74, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨77, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨79, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨80, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨82, [(216,224),(224,232),(232,236)]⟩,
  ⟨83, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨84, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨85, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨86, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨87, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨88, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨90, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨91, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨96, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨127, [(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨128, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨132, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨133, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨136, [(212,216),(216,224),(224,232),(240,244),(244,248)]⟩,
  ⟨137, [(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨142, [(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨143, [(188,190),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨144, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨145, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨146, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨147, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨148, [(188,190),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨150, [(200,204),(204,208),(208,212)]⟩,
  ⟨187, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨188, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(188,190),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨192, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨193, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨196, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨197, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨199, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨203, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨204, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨205, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨216, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨223, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨226, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 188 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨3, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨4, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨5, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨7, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨8, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨9, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨10, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨11, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨13, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨14, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨17, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨19, [(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨21, [(190,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨22, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨23, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨28, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨30, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨33, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨35, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨36, [(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨37, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨38, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨39, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨40, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(230,232),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨42, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨43, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨44, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨59, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨60, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨74, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨79, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨80, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨84, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨85, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨86, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨87, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨88, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨89, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨90, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨93, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨94, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨97, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨101, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(168,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(190,192),(192,224),(224,256),(256,264)]⟩,
  ⟨125, [(192,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨128, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨132, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨133, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨134, [(236,238),(238,240),(240,242),(242,244),(244,246)]⟩,
  ⟨135, [(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨136, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨137, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨139, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨141, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨142, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨143, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨144, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨145, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨146, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨147, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨148, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨149, [(190,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨150, [(196,198),(198,200),(200,202),(202,204),(204,208),(208,210),(210,212)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨188, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨189, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨190, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨192, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨193, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨196, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨197, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨199, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨200, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨204, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨205, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨207, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨210, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨212, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨213, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨214, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨215, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨218, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨223, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264)]⟩,
  ⟨226, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨246, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨248, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 188 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨4, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨5, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨7, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨9, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨10, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨11, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨13, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨14, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨17, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨18, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨21, [(188,190),(190,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨22, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨23, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨25, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨26, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨28, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨33, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨34, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨35, [(264,266),(266,268),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨36, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨37, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨38, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨40, [(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨41, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨42, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨54, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨55, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨60, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨61, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨63, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨86, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨87, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨88, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨89, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨90, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨91, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨92, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨93, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨94, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨97, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨98, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨100, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨101, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨102, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨103, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨104, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨105, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨106, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨107, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨108, [(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨110, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨114, [(168,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨117, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(176,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨121, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨122, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨123, [(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨124, [(190,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨128, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨129, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨132, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨133, [(224,226),(226,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258)]⟩,
  ⟨134, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨135, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨136, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨137, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨139, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨142, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨143, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨144, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨145, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨146, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨147, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨148, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨149, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨150, [(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨188, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240)]⟩,
  ⟨189, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨190, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨192, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨193, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨195, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨196, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨197, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨198, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨199, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨200, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨204, [(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨206, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨207, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨208, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨213, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨214, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨215, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨217, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨218, [(68,70),(70,72),(72,76),(76,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨220, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272)]⟩,
  ⟨222, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨223, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨228, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨229, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨238, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨240, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨243, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨244, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨246, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨248, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨249, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨252, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 188 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨4, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨5, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨7, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨9, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨10, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨13, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨14, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨15, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨17, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨18, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨21, [(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨22, [(190,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨25, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨26, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(206,208),(208,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(230,232),(306,308),(308,310)]⟩,
  ⟨32, [(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨33, [(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨34, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨35, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨36, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨37, [(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨38, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨40, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨41, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨42, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨44, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(218,220),(220,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨57, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨61, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨67, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨72, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨73, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨76, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨87, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨88, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨89, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨90, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨91, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨92, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨93, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨94, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨95, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨96, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨97, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨98, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨100, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨101, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨102, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨103, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨104, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨105, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨106, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨107, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨108, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨120, [(182,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨121, [(184,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨122, [(186,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨123, [(190,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨124, [(192,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨128, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨129, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨130, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨131, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨133, [(226,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨134, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨135, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨136, [(212,216),(216,224),(224,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨137, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨139, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨142, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨143, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨144, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨145, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨146, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨147, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨148, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨149, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨188, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨189, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨190, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨192, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨193, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨195, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨196, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨197, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨198, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨199, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨200, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨201, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨202, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨203, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨204, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨205, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨206, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨207, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨208, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨209, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨210, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨211, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨212, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨213, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨214, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨215, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨216, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨217, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨218, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨219, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨220, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨222, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨223, [(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨224, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨225, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨229, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨235, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨236, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨238, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨244, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨246, [(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨247, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨248, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨249, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨250, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨251, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨252, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨253, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨254, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨255, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 188 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346)]⟩,
  ⟨2, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨3, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨4, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨5, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨9, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨10, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨13, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨14, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨15, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨16, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨17, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨18, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨19, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨20, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨21, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨22, [(190,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨26, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨27, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨28, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨29, [(206,208),(208,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(230,232),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨32, [(136,138),(138,140),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨33, [(136,138),(138,140),(140,142),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨34, [(138,140),(140,142),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨35, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨36, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346)]⟩,
  ⟨37, [(254,256),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨38, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨39, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨40, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨42, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨43, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨44, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(218,220),(220,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨46, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨48, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨49, [(204,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨50, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨51, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨52, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨53, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨54, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨57, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨58, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨59, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨62, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨64, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨65, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨66, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨67, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨68, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨73, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨74, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨76, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨88, [(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨89, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨90, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨91, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨92, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨93, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨94, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨95, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨96, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨97, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨98, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨99, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨100, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨101, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨102, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨103, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨104, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨105, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨108, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨110, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨114, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨115, [(174,176),(176,184),(184,192),(192,224),(224,256)]⟩,
  ⟨116, [(176,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨120, [(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨123, [(190,192),(192,208),(208,224),(224,256),(256,260)]⟩,
  ⟨124, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨129, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨130, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨131, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨133, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨134, [(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨135, [(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨136, [(212,216),(216,224),(224,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨137, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨138, [(200,202),(202,204),(204,208),(208,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨139, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨142, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨143, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨144, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨145, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨146, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨147, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨148, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨149, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨188, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨189, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨190, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨191, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨192, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨193, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨194, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨195, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨196, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨197, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨198, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨199, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨200, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨201, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨202, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨203, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨204, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨205, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨206, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨207, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨208, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨209, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨210, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨211, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨212, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨213, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨214, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨215, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨216, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨217, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨218, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨219, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨220, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨222, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨223, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨224, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨225, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,264)]⟩,
  ⟨226, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨229, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨235, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨236, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨238, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(216,218),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨240, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨243, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨244, [(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(60,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨246, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨247, [(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨248, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨249, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨250, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨251, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨252, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨253, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨254, [(82,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨255, [(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 188 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨1, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨2, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨3, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨4, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨5, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨7, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨8, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨10, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨11, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨15, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨16, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨18, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨19, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨20, [(190,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨21, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨22, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨23, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨24, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨25, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨26, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨27, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨28, [(204,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨29, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(300,304),(304,308),(308,312)]⟩,
  ⟨32, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨33, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨34, [(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨35, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨36, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨37, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨38, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨40, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨41, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(208,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨51, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨53, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(180,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(172,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨60, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨72, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨74, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨77, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨79, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨80, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨83, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨84, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨85, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨86, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨87, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨88, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨90, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨91, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨93, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨94, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨96, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨99, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨102, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(158,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(176,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨120, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨121, [(184,192),(192,256),(256,264)]⟩,
  ⟨122, [(186,188),(188,192),(192,224),(224,256),(256,264)]⟩,
  ⟨123, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨124, [(192,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨129, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨130, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨131, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨133, [(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨134, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨135, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨136, [(212,214),(214,216),(216,224),(224,228),(228,230),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨137, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨138, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨139, [(200,204),(204,208),(208,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨140, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨143, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨144, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨146, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨147, [(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨188, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨189, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨190, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨192, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨193, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨195, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨196, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨197, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨198, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨199, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨201, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨202, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨203, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨204, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨205, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨206, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨208, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨209, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨210, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨216, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨223, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨226, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨241, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨244, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨245, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨246, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨248, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨249, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨250, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨251, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨253, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨254, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 188 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨1, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨2, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨3, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨4, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨5, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨7, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨8, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨11, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨12, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨13, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨17, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨18, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨19, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨20, [(188,190),(190,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨21, [(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨22, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨23, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨25, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨26, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨27, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨29, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨32, [(276,278),(278,280),(280,282),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨33, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨34, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨35, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨36, [(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨37, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨38, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨39, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨40, [(228,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(184,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨56, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(174,176),(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨60, [(172,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨61, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨63, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨80, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨84, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨85, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨86, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨87, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨88, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨89, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨90, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨93, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨94, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨97, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨101, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨102, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨104, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨105, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨107, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨108, [(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨114, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨116, [(174,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨117, [(176,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨120, [(182,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨121, [(184,188),(188,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨123, [(190,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨124, [(192,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨130, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨131, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨133, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨134, [(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨135, [(240,242),(244,246)]⟩,
  ⟨136, [(212,214),(214,216),(216,224),(224,228),(228,230),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨137, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨138, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨139, [(200,204),(204,208),(208,224),(224,232),(232,240),(240,242),(242,244),(244,246)]⟩,
  ⟨140, [(198,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨143, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨144, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨146, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨147, [(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨188, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨189, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨190, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨192, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨193, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨195, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨196, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨199, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨200, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨201, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨202, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨203, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨204, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨205, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨207, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨210, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨211, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨212, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨213, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨214, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨219, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨220, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨221, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨223, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨229, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,204),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨245, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨249, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨250, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨253, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨254, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨255, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 188 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨1, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨2, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨3, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨4, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨5, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨7, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨8, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨9, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨12, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨17, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨19, [(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨20, [(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨21, [(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨22, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨23, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨25, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨27, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨28, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨32, [(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨33, [(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨34, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨35, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨36, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨37, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨38, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨39, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨40, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨42, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨43, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨44, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(180,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨61, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨67, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨68, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨69, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨71, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨72, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨73, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨75, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨76, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨85, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨86, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨87, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨88, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨89, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨90, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨91, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨93, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨94, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨97, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨98, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨99, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨100, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨101, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨102, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨103, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨104, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨105, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨106, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨107, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨115, [(172,174),(174,176),(176,192),(192,256),(256,258)]⟩,
  ⟨116, [(174,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨117, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨120, [(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨123, [(190,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨127, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨131, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨133, [(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨136, [(212,214),(214,216),(216,224),(224,228),(238,240),(240,242),(242,244),(244,246)]⟩,
  ⟨137, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246)]⟩,
  ⟨138, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246)]⟩,
  ⟨139, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246)]⟩,
  ⟨140, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨143, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨144, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨146, [(194,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨147, [(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨188, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240)]⟩,
  ⟨189, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨190, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨192, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨193, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨195, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨196, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨200, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨201, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨202, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨203, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨204, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨205, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨206, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨207, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨208, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨209, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨210, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨211, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨212, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨213, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨215, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨216, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨217, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨218, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨219, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨220, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨221, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨222, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨224, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨229, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨236, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨246, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨247, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨248, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨249, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨251, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨252, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨254, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨255, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 188 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354)]⟩,
  ⟨1, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨2, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨3, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨4, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨5, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨7, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨8, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨9, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨12, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨13, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨14, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨17, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨18, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨19, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨21, [(188,190),(190,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨22, [(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨26, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨28, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨32, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨33, [(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨34, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨35, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨36, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨37, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨38, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨39, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨40, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨41, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨42, [(222,224),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨44, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨47, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨49, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨52, [(192,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨53, [(188,190),(190,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358),(358,360)]⟩,
  ⟨55, [(184,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨56, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨57, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨58, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨59, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨60, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨61, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨62, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨64, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨65, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨66, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨67, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨68, [(178,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨72, [(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨73, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨75, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨87, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨88, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨89, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨90, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨91, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨92, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨93, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨94, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨95, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨96, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨97, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨98, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨99, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨100, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨101, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨102, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨103, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨104, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨105, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨107, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨108, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨109, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨110, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨114, [(172,174),(174,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨115, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨116, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨118, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨121, [(188,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨123, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨125, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨127, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨128, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨131, [(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨133, [(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨136, [(212,214),(214,216),(216,224),(224,228)]⟩,
  ⟨137, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨138, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨139, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨140, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨143, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨144, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨146, [(194,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨147, [(198,200),(200,202),(202,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨188, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨189, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨190, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨191, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨192, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨193, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨194, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨195, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨196, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨200, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨201, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨202, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨203, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨204, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨205, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨206, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨207, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨208, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨209, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨210, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨211, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨212, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨213, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨215, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨216, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨217, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨218, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨220, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨221, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨222, [(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨223, [(56,57),(57,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨224, [(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨225, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,264)]⟩,
  ⟨226, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨229, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨235, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨236, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨238, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨241, [(56,57),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨243, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨244, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨245, [(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨246, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨247, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨248, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨250, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨253, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨254, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 188 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨1, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨2, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨3, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨4, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨5, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨6, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨7, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨8, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨9, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨10, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨11, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨12, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨13, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨14, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨15, [(173,174),(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨16, [(176,177),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨18, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨21, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨22, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨23, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨24, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨25, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨26, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(204,206),(206,208),(208,216),(216,224),(224,240),(240,242)]⟩,
  ⟨30, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230),(230,232),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨32, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨33, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨34, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨35, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨36, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨37, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨38, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨39, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨40, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨41, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨42, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨44, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366)]⟩,
  ⟨47, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨49, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨50, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨52, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨53, [(190,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨54, [(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨55, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨56, [(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358),(358,360)]⟩,
  ⟨57, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨58, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨59, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨60, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨61, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(176,177),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨63, [(176,177),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨64, [(176,177),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨65, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨66, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨67, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨68, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨69, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨70, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨71, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨72, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨74, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨76, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨82, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨87, [(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176)]⟩,
  ⟨88, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨89, [(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨90, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨91, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨92, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨93, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨94, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨95, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨96, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨97, [(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨98, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨99, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨100, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨101, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨102, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨103, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨104, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨105, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨106, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨107, [(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(164,165),(165,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨109, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨110, [(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(169,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(171,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨113, [(172,173),(173,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨114, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨115, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨119, [(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨121, [(188,190),(190,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨122, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨125, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨126, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨128, [(206,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨129, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨131, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246)]⟩,
  ⟨136, [(212,214),(214,216),(216,224),(224,228)]⟩,
  ⟨137, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242)]⟩,
  ⟨138, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨139, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨140, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨142, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨143, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨144, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨146, [(194,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222)]⟩,
  ⟨147, [(198,200),(200,202),(202,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨186, [(220,222),(222,224),(224,226)]⟩,
  ⟨187, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨188, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨189, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨190, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨191, [(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨192, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨193, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨194, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨195, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨196, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(130,131),(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨200, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨201, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨202, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨203, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨204, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨205, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨206, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨207, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨208, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨209, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨210, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨211, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨212, [(75,76),(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨213, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨214, [(70,71),(71,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨215, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨216, [(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨217, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨218, [(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨219, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨220, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(56,57),(57,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨222, [(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨223, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨224, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨225, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,264)]⟩,
  ⟨226, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨229, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨230, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨231, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨234, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨235, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨236, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨237, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨238, [(51,52),(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨240, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨241, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨243, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨244, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨245, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨246, [(62,63),(63,64),(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨247, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨248, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨249, [(68,69),(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨250, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨251, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨252, [(76,77),(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨253, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨254, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨255, [(85,86),(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 188 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((208:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((86016:ℝ)/65536)
    · have hL1 : f ∈ Icc ((77824:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((81920:ℝ)/65536)
      · have hL2 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 188| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 188 200 4 8 77824 81920 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 188| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 188 200 4 8 81920 86016 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((86016:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((90112:ℝ)/65536)
      · have hL2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 188| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 188 200 4 8 86016 90112 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((94208:ℝ)/65536)
        · have hL3 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 188| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 200| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 188 200 4 8 90112 94208 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
        · have hR3 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 188| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 200| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 188 200 4 8 94208 98304 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : β ∈ Icc ((208:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((86016:ℝ)/65536)
    · have hL1 : f ∈ Icc ((77824:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((81920:ℝ)/65536)
      · have hL2 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 188| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 188 216 4 8 77824 81920 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 188| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 188 216 4 8 81920 86016 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
    · have hR1 : f ∈ Icc ((86016:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((90112:ℝ)/65536)
      · have hL2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 188| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 188 216 4 8 86016 90112 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
      · have hR2 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((94208:ℝ)/65536)
        · have hL3 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 188| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 188 216 4 8 90112 94208 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
        · have hR3 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 188| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 188 216 4 8 94208 98304 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
