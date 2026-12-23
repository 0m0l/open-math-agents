import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
  ⟨0, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨1, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨2, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨3, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨4, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨5, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨6, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨7, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨8, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨9, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨10, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨11, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨17, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨19, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨20, [(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨21, [(188,190),(190,192),(192,256),(256,260),(260,262)]⟩,
  ⟨22, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨25, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨27, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨30, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨31, [(210,212),(212,216),(216,224),(224,232),(232,234),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨32, [(218,220),(220,224),(224,228),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨33, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334)]⟩,
  ⟨34, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨35, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨36, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨37, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨38, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨39, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨40, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨42, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨44, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨57, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨59, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨62, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨66, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨67, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨68, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨75, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨76, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨77, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨81, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨83, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨84, [(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨85, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨86, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨87, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨88, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨89, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨90, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨91, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨93, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨94, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨98, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨100, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨102, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨103, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨104, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨105, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨106, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨107, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨114, [(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨115, [(174,176),(176,192),(192,256),(256,258)]⟩,
  ⟨116, [(176,184),(184,192),(192,256),(256,258)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨120, [(184,188),(188,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,258)]⟩,
  ⟨122, [(190,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨123, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨127, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨130, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨131, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨133, [(224,228),(228,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨137, [(212,214),(214,216),(216,224),(224,228)]⟩,
  ⟨138, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨139, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨140, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨141, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨142, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨143, [(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨144, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨145, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨146, [(198,200),(200,204),(204,208),(208,216),(216,220),(220,222)]⟩,
  ⟨147, [(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨179, [(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨180, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨181, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨182, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨183, [(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨192, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨193, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨196, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨197, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨200, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨201, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨202, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨203, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨204, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨205, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨206, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨207, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨208, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨209, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨210, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨212, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨214, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨215, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨216, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨217, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨220, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨222, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨224, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨225, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨227, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨228, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨230, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨247, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨249, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨252, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨254, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨255, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 180 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354)]⟩,
  ⟨1, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨2, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨3, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨4, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨5, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨6, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨7, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨8, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨9, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨10, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨11, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨12, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨17, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨18, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨19, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨21, [(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨22, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨23, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨24, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨26, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨30, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨31, [(210,212),(212,216),(216,224),(224,232),(232,234),(234,236),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨32, [(218,220),(220,224),(224,228),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨33, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨34, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨35, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨36, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨37, [(246,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨38, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨39, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨40, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨41, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨42, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨43, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨44, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨51, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨53, [(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨54, [(184,186),(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨56, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨58, [(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354)]⟩,
  ⟨59, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨60, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨61, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨62, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨64, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨65, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨66, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨67, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨68, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨69, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨70, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨71, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨72, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨73, [(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨74, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨75, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨76, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨77, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨78, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨80, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨81, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨83, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨86, [(152,153),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨87, [(151,152),(152,153),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨88, [(150,151),(151,152),(152,153),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨89, [(150,151),(151,152),(152,153),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨90, [(149,150),(150,151),(151,152),(152,153),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨91, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨92, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨93, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨94, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨95, [(147,148),(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨96, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨97, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨98, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨100, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨101, [(152,153),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨102, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨103, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨104, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨105, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨107, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨108, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨109, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨110, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨114, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨115, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨116, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨117, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨118, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨119, [(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨121, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨125, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨128, [(206,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨129, [(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨131, [(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨133, [(224,226),(226,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240)]⟩,
  ⟨137, [(212,216),(216,224),(224,228)]⟩,
  ⟨138, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨139, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236),(236,238)]⟩,
  ⟨140, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨141, [(198,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨142, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨143, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨144, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨145, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨146, [(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨147, [(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨192, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨193, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨196, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨197, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨198, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨200, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨201, [(122,123),(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨202, [(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨203, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨204, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨205, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨206, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨207, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨208, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨209, [(90,91),(91,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨210, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨211, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨212, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨213, [(78,79),(79,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨214, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨215, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨216, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨217, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨219, [(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨220, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨222, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨223, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨226, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨228, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨237, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨238, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨239, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨242, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨243, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨244, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨247, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨248, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨249, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨250, [(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨251, [(76,77),(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨252, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨253, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨254, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨255, [(87,88),(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 180 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨1, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨2, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨3, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨4, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨5, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨6, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨7, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨8, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨9, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨10, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨11, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨12, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨13, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨14, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨15, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨16, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨17, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨18, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨19, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨20, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨21, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨22, [(187,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨23, [(188,189),(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨24, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨25, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨26, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨28, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨30, [(203,204),(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨31, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨32, [(216,217),(217,218),(218,220),(220,224),(224,228),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨33, [(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨34, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨35, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨36, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨37, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨38, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨39, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨40, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨41, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨42, [(223,224),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨43, [(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨44, [(215,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨46, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨47, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨49, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨51, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨52, [(191,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨53, [(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨54, [(185,186),(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨55, [(183,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨56, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358),(358,360)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨58, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨59, [(174,176),(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354)]⟩,
  ⟨60, [(173,174),(174,176),(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨61, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨62, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨63, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨64, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨65, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨66, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨67, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨68, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨69, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨70, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨71, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨72, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨73, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306)]⟩,
  ⟨74, [(185,186),(186,187),(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨75, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨76, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨77, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨78, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨79, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨80, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨81, [(206,207),(207,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨82, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨83, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨85, [(166,167),(167,168),(168,169),(169,170),(170,171)]⟩,
  ⟨86, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183)]⟩,
  ⟨87, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192)]⟩,
  ⟨88, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199)]⟩,
  ⟨89, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204)]⟩,
  ⟨90, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,207),(207,208),(208,209)]⟩,
  ⟨91, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,213)]⟩,
  ⟨92, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨93, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨94, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨95, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨96, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨97, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨98, [(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨99, [(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨100, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨101, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨102, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨103, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨104, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨105, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨106, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨107, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(164,165),(165,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨109, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨110, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(169,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(171,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(173,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨114, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨115, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨116, [(179,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨117, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(183,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(185,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(189,190),(190,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨124, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨125, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨126, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨128, [(207,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨129, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨130, [(213,214),(214,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨131, [(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨133, [(226,227),(230,232),(232,234)]⟩,
  ⟨137, [(210,211),(211,212),(212,214),(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨138, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨139, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨140, [(198,199),(199,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨141, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨142, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨143, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨144, [(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨145, [(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨146, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,221)]⟩,
  ⟨147, [(199,200),(200,201),(201,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213)]⟩,
  ⟨187, [(213,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(199,200),(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨190, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨192, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨193, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨196, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨197, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨198, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨199, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨200, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨201, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨202, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨203, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨204, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨205, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨206, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨207, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨208, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨209, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨210, [(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨211, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨212, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨213, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨215, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨216, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨217, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨218, [(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨219, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨221, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨223, [(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨232, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨234, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨235, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨237, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨238, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(223,224),(224,225),(225,226),(226,227)]⟩,
  ⟨239, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204),(215,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨242, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨243, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨244, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨247, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨248, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨249, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨250, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨251, [(74,75),(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨252, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨253, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨254, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨255, [(85,86),(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 180 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨1, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨2, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨3, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨4, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨5, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨6, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨7, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨8, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨9, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,299),(299,300),(300,301)]⟩,
  ⟨10, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300)]⟩,
  ⟨11, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,293),(293,294),(294,295),(295,296)]⟩,
  ⟨12, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292),(292,293)]⟩,
  ⟨13, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨14, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨15, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨16, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨17, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨18, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨19, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨20, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨21, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨22, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨23, [(187,188),(188,190),(190,192),(192,256),(256,260),(260,262)]⟩,
  ⟨24, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨25, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨26, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨27, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨28, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨29, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨30, [(202,203),(203,204),(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,241),(241,242),(298,299),(299,300),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨31, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,237),(288,289),(289,290),(290,291),(291,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨32, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,229),(229,230),(279,280),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨33, [(270,271),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨34, [(264,265),(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨35, [(258,259),(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨36, [(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨37, [(247,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨38, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨39, [(237,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨40, [(232,233),(233,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨41, [(228,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨42, [(224,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨44, [(217,218),(218,220),(220,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨45, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨47, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨48, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨49, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨50, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨52, [(192,200),(200,208),(208,224),(224,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨53, [(189,190),(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨55, [(184,186),(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨56, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨57, [(179,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358),(358,360)]⟩,
  ⟨58, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨59, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨60, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨61, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨62, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨64, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨65, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨66, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨67, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨68, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨69, [(177,178),(178,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨70, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨71, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨72, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨73, [(184,185),(185,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨74, [(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨75, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,299),(299,300)]⟩,
  ⟨76, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨77, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨78, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨79, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277)]⟩,
  ⟨80, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨82, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨83, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237),(237,238),(238,239)]⟩,
  ⟨87, [(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180)]⟩,
  ⟨88, [(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191)]⟩,
  ⟨89, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197)]⟩,
  ⟨90, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202),(202,203)]⟩,
  ⟨91, [(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,205),(205,206),(206,207)]⟩,
  ⟨92, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,211)]⟩,
  ⟨93, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,215)]⟩,
  ⟨94, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨95, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,221)]⟩,
  ⟨96, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨97, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨98, [(155,156),(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨99, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨100, [(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨101, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨102, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨103, [(162,163),(163,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨104, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨106, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨107, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨109, [(169,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨110, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨111, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨112, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨113, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨114, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨115, [(179,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨116, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨117, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨118, [(185,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨119, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨120, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨121, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨123, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨124, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨125, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨126, [(203,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨127, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨128, [(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨129, [(211,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨130, [(214,216),(216,224),(224,232),(232,240),(240,242),(242,244),(244,245),(245,246)]⟩,
  ⟨131, [(217,218),(218,220),(220,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,243),(243,244)]⟩,
  ⟨132, [(221,222),(222,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,239),(239,240),(240,241),(241,242)]⟩,
  ⟨133, [(231,232),(232,233),(233,234),(234,235),(236,237)]⟩,
  ⟨137, [(210,211),(211,212),(212,216),(216,220),(220,224),(224,228)]⟩,
  ⟨138, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,233),(233,234),(234,235)]⟩,
  ⟨139, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236),(236,237),(237,238),(238,239)]⟩,
  ⟨140, [(198,199),(199,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(237,238),(238,239),(239,240)]⟩,
  ⟨141, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨142, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨143, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,233)]⟩,
  ⟨144, [(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨145, [(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨146, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨147, [(199,200),(200,201),(201,202),(202,204),(204,206),(206,208),(208,210),(210,211),(211,212)]⟩,
  ⟨187, [(212,213),(213,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨189, [(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨190, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨192, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨193, [(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨194, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨195, [(150,151),(151,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨196, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,261),(261,262)]⟩,
  ⟨197, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨198, [(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨199, [(128,129),(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨200, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨201, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨202, [(114,115),(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨203, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨204, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨205, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨206, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨207, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨208, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨209, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨210, [(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨211, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨212, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨213, [(74,75),(75,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨214, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨215, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨216, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨217, [(64,65),(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨218, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨219, [(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨220, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨221, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨222, [(56,57),(57,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨223, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨224, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨225, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨226, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨227, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨228, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨230, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨231, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨232, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨233, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨234, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨235, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨236, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨237, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,211)]⟩,
  ⟨238, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204),(222,224),(224,225),(225,226),(226,227)]⟩,
  ⟨239, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201),(201,202),(215,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨240, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202),(202,203),(207,208),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨241, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨242, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨243, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨244, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨245, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨246, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨247, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨248, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨249, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277)]⟩,
  ⟨250, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨251, [(72,73),(73,74),(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨252, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨253, [(77,78),(78,79),(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨254, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨255, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282),(282,283)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 180 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨1, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨2, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨3, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨4, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨5, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨6, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨10, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨11, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨17, [(182,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨18, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨19, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨21, [(188,192),(192,256),(256,258),(258,260)]⟩,
  ⟨22, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨23, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨24, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨25, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨27, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨28, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨30, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(290,292),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨31, [(210,212),(212,216),(216,224),(224,232),(232,234),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨32, [(218,220),(220,224),(224,228),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨33, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨34, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨35, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨36, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨37, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨38, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨39, [(228,230),(230,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨40, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨41, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨42, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨43, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨44, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨45, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨48, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨49, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨50, [(192,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨52, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨53, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨54, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨55, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(174,176),(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨57, [(172,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨58, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨59, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨62, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨67, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨68, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨77, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨78, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨79, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨80, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨81, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨83, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨84, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨85, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨86, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨87, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨88, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨89, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨90, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨91, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨93, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨94, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨97, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨98, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨99, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨100, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨101, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨102, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨103, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨104, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨105, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨107, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨108, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨109, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨110, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨111, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨114, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(184,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(188,190),(190,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨123, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨124, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨125, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨126, [(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨127, [(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨128, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨129, [(212,216),(216,224),(224,240),(240,242),(242,244)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨131, [(218,220),(220,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨132, [(224,228),(228,230),(230,232),(232,234)]⟩,
  ⟨137, [(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,228)]⟩,
  ⟨139, [(206,208),(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨140, [(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨141, [(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨142, [(202,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨143, [(202,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨144, [(204,206),(206,208),(208,212),(212,216),(216,218)]⟩,
  ⟨164, [(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨165, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨166, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨167, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨168, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨169, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨170, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨171, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨172, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨173, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨174, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨175, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨176, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨177, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨178, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨179, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨180, [(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨181, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨182, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨183, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨184, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨185, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨186, [(284,286),(286,288),(288,290)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨192, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨193, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨196, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨198, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨199, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨200, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨201, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨202, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨203, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨204, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨205, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨206, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨207, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨208, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨209, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨214, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨215, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨216, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨217, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨219, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨220, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨222, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨223, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨226, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨228, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨231, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨232, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨244, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨246, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨248, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨249, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨250, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨251, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨252, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨253, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨254, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨255, [(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 180 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨1, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨2, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨3, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨4, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨5, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨6, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨7, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨9, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨10, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨11, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨16, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨17, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨18, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨19, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨21, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨22, [(188,192),(192,256),(256,258),(258,260)]⟩,
  ⟨23, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨24, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨25, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨27, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨30, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,238),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨31, [(210,212),(212,216),(216,224),(224,232),(232,234),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨32, [(218,220),(220,224),(224,228),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨33, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨34, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨35, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨36, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨37, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨38, [(236,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨39, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨40, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨41, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨42, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨43, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨44, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366)]⟩,
  ⟨47, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨48, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨49, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨50, [(192,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨51, [(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨52, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨53, [(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨55, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨56, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨57, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨58, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨59, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354)]⟩,
  ⟨60, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨61, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨63, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨64, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨65, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨66, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨67, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨68, [(161,162),(162,163),(163,164),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨69, [(162,163),(163,164),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨70, [(163,164),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨71, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨72, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨73, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306)]⟩,
  ⟨74, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨75, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨76, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨77, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨78, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨79, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨80, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨81, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨83, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨84, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164)]⟩,
  ⟨85, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164)]⟩,
  ⟨86, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨87, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨88, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨89, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨90, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨91, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨92, [(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨93, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨94, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨95, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨96, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨97, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨98, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨99, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨100, [(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨101, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨102, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨103, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨104, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨105, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨106, [(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨107, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨109, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨110, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨111, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(182,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨118, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨119, [(188,190),(190,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨120, [(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨121, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨123, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨124, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨125, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨126, [(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨127, [(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨128, [(210,212),(212,216),(216,224),(224,240),(240,242)]⟩,
  ⟨129, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨131, [(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨137, [(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨138, [(208,210),(210,212),(212,216),(216,224),(224,228)]⟩,
  ⟨139, [(206,208),(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨140, [(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨141, [(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨142, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨143, [(202,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨144, [(204,206),(206,208),(208,212),(212,216),(216,218)]⟩,
  ⟨167, [(260,262),(262,264)]⟩,
  ⟨168, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨169, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨170, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨171, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨172, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨173, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨174, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨175, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨176, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨177, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨178, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨179, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨180, [(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨181, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨182, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨183, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨184, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨187, [(214,216),(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨192, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨193, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨196, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(130,131),(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨200, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨201, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨202, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨203, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨204, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨205, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨206, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨207, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨208, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨209, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨210, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨211, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨212, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨213, [(78,79),(79,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨214, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨215, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨216, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨217, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨219, [(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨220, [(64,65),(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨223, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨227, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨233, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨235, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨237, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨238, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨239, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨241, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨242, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨243, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨244, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨245, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨246, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨247, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨248, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨249, [(74,75),(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨250, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨251, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨252, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨253, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨254, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨255, [(91,92),(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 180 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨1, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨2, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨3, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨4, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨5, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨6, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨7, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨8, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292)]⟩,
  ⟨9, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨10, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨11, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨12, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284)]⟩,
  ⟨13, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨14, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278),(278,279)]⟩,
  ⟨15, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277)]⟩,
  ⟨16, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨17, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨18, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨19, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨20, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨21, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨22, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨23, [(186,187),(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨24, [(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨25, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨26, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨27, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨28, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨29, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,243),(243,244),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨30, [(202,203),(203,204),(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241),(288,289),(289,290),(290,291),(291,292),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨31, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨32, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,229),(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨33, [(264,265),(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨34, [(258,259),(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨35, [(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨36, [(246,247),(247,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨37, [(241,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨38, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨39, [(231,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨40, [(227,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨41, [(222,224),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨42, [(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨43, [(215,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨44, [(211,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨46, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨47, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨48, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨49, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨50, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨51, [(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨52, [(187,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨53, [(184,186),(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨55, [(179,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨56, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨57, [(174,175),(175,176),(176,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358),(358,360)]⟩,
  ⟨58, [(172,173),(173,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨59, [(170,171),(171,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨60, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨61, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨62, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨64, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨65, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨66, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨67, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨68, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨69, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨70, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨71, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨73, [(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨74, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨75, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨76, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(193,194),(194,195),(195,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨78, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨79, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨80, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨81, [(206,207),(207,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨82, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨83, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237),(237,238),(238,239)]⟩,
  ⟨85, [(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173)]⟩,
  ⟨86, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183)]⟩,
  ⟨87, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191)]⟩,
  ⟨88, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198)]⟩,
  ⟨89, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204)]⟩,
  ⟨90, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,207),(207,208)]⟩,
  ⟨91, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,211),(211,212)]⟩,
  ⟨92, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,215)]⟩,
  ⟨93, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨94, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨95, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨96, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨97, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨98, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨99, [(155,156),(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨100, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨101, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨102, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨103, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨105, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨106, [(166,167),(167,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨107, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,241)]⟩,
  ⟨109, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨110, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨111, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨112, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨114, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨115, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨116, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨117, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨118, [(188,189),(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨119, [(190,191),(191,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨120, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨121, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨122, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨123, [(200,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨124, [(202,204),(204,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨125, [(205,206),(206,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨126, [(207,208),(208,224),(224,240),(240,242)]⟩,
  ⟨127, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,241)]⟩,
  ⟨128, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨129, [(215,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨130, [(219,220),(220,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨131, [(223,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨137, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨138, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,228)]⟩,
  ⟨139, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨140, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨141, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨142, [(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨143, [(199,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨144, [(201,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨170, [(264,265),(265,266),(266,267),(267,268),(268,269)]⟩,
  ⟨171, [(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274)]⟩,
  ⟨172, [(261,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277)]⟩,
  ⟨173, [(261,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279)]⟩,
  ⟨174, [(261,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281)]⟩,
  ⟨175, [(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨176, [(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284)]⟩,
  ⟨177, [(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285)]⟩,
  ⟨178, [(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290)]⟩,
  ⟨179, [(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨180, [(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨181, [(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨182, [(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨183, [(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨184, [(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨185, [(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨187, [(213,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨189, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨190, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨191, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨192, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨193, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨194, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨195, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨196, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨197, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨198, [(134,135),(135,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨199, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨200, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨201, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨202, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨203, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨204, [(106,107),(107,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283),(283,284)]⟩,
  ⟨205, [(102,103),(103,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨206, [(98,99),(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288)]⟩,
  ⟨207, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289),(289,290)]⟩,
  ⟨208, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨209, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨210, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291)]⟩,
  ⟨211, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨212, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291)]⟩,
  ⟨213, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨214, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨215, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨216, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨217, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285)]⟩,
  ⟨218, [(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨219, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨220, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨221, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨222, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨223, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨225, [(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨226, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨227, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨228, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,257),(257,258)]⟩,
  ⟨229, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨231, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨232, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨233, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨234, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨235, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨236, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨237, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211)]⟩,
  ⟨238, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204),(204,205),(223,224),(224,225),(225,226),(226,227)]⟩,
  ⟨239, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201),(201,202),(215,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨240, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202),(202,203),(207,208),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨242, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨243, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨244, [(62,63),(63,64),(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨245, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨246, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨247, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨248, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨249, [(72,73),(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨250, [(74,75),(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨251, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨252, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277)]⟩,
  ⟨253, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨254, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨255, [(89,90),(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 180 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354)]⟩,
  ⟨1, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨2, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨3, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨4, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨5, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨6, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨7, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨8, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨9, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨10, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨11, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨12, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨13, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨14, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨15, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨16, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨17, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨18, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨19, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨20, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨21, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨22, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨23, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,260)]⟩,
  ⟨24, [(186,187),(187,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨25, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨26, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨27, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨28, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨29, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨30, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨31, [(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨32, [(218,220),(220,224),(224,228),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨33, [(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨34, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨35, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨36, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨37, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨38, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨39, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨40, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨41, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨45, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨46, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨47, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨48, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨50, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368)]⟩,
  ⟨51, [(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨52, [(187,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨53, [(185,186),(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨55, [(179,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨56, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362)]⟩,
  ⟨57, [(175,176),(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360),(360,362)]⟩,
  ⟨58, [(173,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358),(358,360)]⟩,
  ⟨59, [(171,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨60, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨61, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨62, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨63, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨64, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨65, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨66, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨67, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨68, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨69, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨70, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨71, [(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨72, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨73, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨74, [(185,186),(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨75, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨76, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨77, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨79, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨80, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨82, [(210,211),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨83, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238)]⟩,
  ⟨86, [(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174)]⟩,
  ⟨87, [(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186)]⟩,
  ⟨88, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194)]⟩,
  ⟨89, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,197),(197,198),(198,199),(199,200)]⟩,
  ⟨90, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,203),(203,204),(204,205)]⟩,
  ⟨91, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,207),(207,208),(208,209)]⟩,
  ⟨92, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨93, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨94, [(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨95, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨96, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨97, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨98, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨99, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨100, [(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨101, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨102, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨103, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨104, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨105, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(166,167),(167,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨107, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨108, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨109, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨110, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨111, [(173,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨112, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨113, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨114, [(179,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨115, [(181,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨117, [(185,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨118, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨120, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨121, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨123, [(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨124, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨125, [(203,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨126, [(205,206),(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨127, [(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨128, [(210,212),(212,216),(216,224),(224,240),(240,242)]⟩,
  ⟨129, [(214,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨131, [(220,224),(224,232),(232,234),(234,236)]⟩,
  ⟨132, [(226,228),(228,230)]⟩,
  ⟨137, [(210,211),(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨138, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨139, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨140, [(198,199),(199,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨141, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨142, [(195,196),(196,198),(198,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨143, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨144, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨145, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨146, [(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210),(210,211)]⟩,
  ⟨187, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨189, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨190, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨192, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨193, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨195, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨196, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨200, [(122,123),(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨201, [(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨202, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨203, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨204, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨205, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨206, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨207, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨208, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨209, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨210, [(82,83),(83,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨211, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨212, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨213, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨215, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨216, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨217, [(64,65),(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨218, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨219, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨220, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨221, [(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨223, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨227, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨235, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨236, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨237, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,211)]⟩,
  ⟨238, [(51,52),(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204),(222,224)]⟩,
  ⟨239, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201),(201,202),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202),(207,208),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨242, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨243, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨244, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(62,63),(63,64),(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨247, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨248, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨249, [(68,69),(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨250, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨251, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨252, [(76,77),(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨253, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨254, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨255, [(85,86),(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 180 244 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨1, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨2, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨3, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨4, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨5, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨6, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨7, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨8, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨9, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨10, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨11, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨12, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨13, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨14, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨15, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨16, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨17, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨18, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨19, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨20, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨21, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨22, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨23, [(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨24, [(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨25, [(186,187),(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨26, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨27, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨28, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨29, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244),(244,245),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨30, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,241),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨31, [(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,237),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨32, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,229),(229,230),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨33, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨34, [(257,258),(258,259),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨35, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨36, [(245,246),(246,247),(247,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨37, [(240,241),(241,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨38, [(235,236),(236,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨39, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨40, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨41, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨42, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨43, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨44, [(210,211),(211,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨45, [(207,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨47, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨48, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨49, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨50, [(191,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨51, [(188,189),(189,190),(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨52, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,368)]⟩,
  ⟨53, [(183,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨54, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨55, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364),(364,366)]⟩,
  ⟨56, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨57, [(173,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362)]⟩,
  ⟨58, [(171,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨59, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨60, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨61, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354)]⟩,
  ⟨62, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨63, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨64, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨65, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨66, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨67, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨68, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨69, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨70, [(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨71, [(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨72, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨73, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨74, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨75, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨76, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨77, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨78, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨79, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨80, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨82, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨83, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,239)]⟩,
  ⟨86, [(169,170),(170,171),(171,172),(172,173)]⟩,
  ⟨87, [(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185)]⟩,
  ⟨88, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193)]⟩,
  ⟨89, [(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,195),(195,196),(196,197),(197,198),(198,199)]⟩,
  ⟨90, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204)]⟩,
  ⟨91, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,207),(207,208)]⟩,
  ⟨92, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,211),(211,212)]⟩,
  ⟨93, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,215)]⟩,
  ⟨94, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨95, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,221)]⟩,
  ⟨96, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨97, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨98, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨99, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨100, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨101, [(160,161),(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨102, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨103, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨105, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨106, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨107, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨109, [(173,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨110, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨111, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(178,179),(179,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(180,181),(181,182),(182,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨114, [(182,183),(183,184),(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(184,185),(185,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨116, [(186,187),(187,188),(188,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨117, [(188,189),(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨118, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨119, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨120, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨121, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨122, [(199,200),(200,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨123, [(202,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨124, [(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨125, [(206,208),(208,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨126, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨127, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨128, [(214,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨129, [(217,218),(218,220),(220,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨130, [(221,222),(222,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨137, [(211,212),(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨138, [(206,207),(207,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨139, [(202,203),(203,204),(204,206),(206,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨140, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨141, [(198,199),(199,200),(200,204),(204,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨142, [(197,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨143, [(197,198),(198,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨144, [(199,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨145, [(206,207)]⟩,
  ⟨166, [(257,258),(258,259)]⟩,
  ⟨167, [(256,257),(257,258),(258,259)]⟩,
  ⟨168, [(256,257),(257,258),(258,259),(262,264),(264,266),(266,268)]⟩,
  ⟨169, [(255,256),(256,257),(257,258),(258,259),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨170, [(255,256),(256,257),(257,258),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨171, [(256,257),(257,258),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨172, [(256,257),(257,258),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨173, [(257,258),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨174, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨175, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨176, [(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨177, [(272,274),(274,276),(276,278)]⟩,
  ⟨178, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨179, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨180, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨181, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨182, [(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨187, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨188, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨189, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨190, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨191, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨192, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨193, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨194, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨195, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨196, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨197, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨200, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨201, [(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨202, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨203, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨204, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨205, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨206, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨207, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨208, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨209, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨210, [(82,83),(83,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨211, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨212, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨213, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨215, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨216, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨217, [(64,65),(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨218, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨219, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨220, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨221, [(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨222, [(56,57),(57,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨227, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,257),(257,258)]⟩,
  ⟨229, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨231, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨232, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨233, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨234, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨235, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨236, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨237, [(51,52),(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,211)]⟩,
  ⟨238, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204),(222,224),(224,225),(225,226),(226,227)]⟩,
  ⟨239, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,199),(199,200),(200,201),(215,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨240, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨241, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202),(202,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253)]⟩,
  ⟨242, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨243, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨244, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨245, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨247, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨248, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨249, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨250, [(72,73),(73,74),(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨251, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨252, [(77,78),(78,79),(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨253, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨254, [(83,84),(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨255, [(87,88),(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 180 252 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((240:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 180 232 4 8 81920 86016 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 180 232 4 8 86016 90112 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 180 232 4 8 90112 94208 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 180 232 4 8 94208 98304 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 180 248 4 8 81920 86016 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 180 248 4 8 86016 90112 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 180 248 4 8 90112 94208 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((248:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((248:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut3⟩
          have A : |α-angle 180| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 244| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 180 244 4 4 94208 98304 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : β ∈ Icc ((248:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have A : |α-angle 180| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 252| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 180 252 4 4 94208 98304 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
