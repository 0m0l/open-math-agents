import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨5, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨7, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨8, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨9, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨12, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨14, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨16, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨17, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨18, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨19, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨20, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨21, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨22, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨23, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨25, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨27, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨29, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨32, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨33, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨36, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨37, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨38, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨39, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨40, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨41, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨46, [(208,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨47, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨51, [(148,150),(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨52, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨53, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨54, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨55, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨56, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨57, [(160,162)]⟩,
  ⟨67, [(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨68, [(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨69, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨70, [(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨71, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨74, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨75, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨76, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨77, [(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨78, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨80, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨81, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨82, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨83, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨87, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨88, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨89, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨90, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨91, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨92, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨93, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨94, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨95, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨96, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨97, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨99, [(220,224),(224,228),(228,230),(230,232),(232,234)]⟩,
  ⟨102, [(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨103, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨104, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨105, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨106, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨107, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨108, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨109, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨112, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨114, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨115, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨117, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨118, [(166,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨119, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨120, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(168,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨126, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨131, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨132, [(182,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨133, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨134, [(186,188),(188,192),(192,256),(256,272),(272,280)]⟩,
  ⟨135, [(188,192),(192,256),(256,272),(272,280)]⟩,
  ⟨136, [(190,192),(192,256),(256,272),(272,280)]⟩,
  ⟨137, [(192,256),(256,272),(272,280)]⟩,
  ⟨138, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨140, [(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨141, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨142, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨143, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨144, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨145, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨146, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨147, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨148, [(224,226),(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨149, [(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨150, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨151, [(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨155, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨156, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨157, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨158, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨160, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨162, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨163, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨164, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨165, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨166, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨167, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨168, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨169, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨170, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨171, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨172, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨173, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨174, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨175, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨176, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨177, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨178, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨179, [(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨180, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨181, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨182, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨183, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨184, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨185, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198)]⟩,
  ⟨186, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,240)]⟩,
  ⟨206, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨208, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨211, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨212, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨213, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨214, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨215, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨216, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨217, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨218, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨219, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨223, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨224, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨225, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨226, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨227, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨228, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨230, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨231, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨232, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨236, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨238, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨239, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨244, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨248, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 20 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨7, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨9, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨12, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨16, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨17, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨18, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨19, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨20, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨21, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨22, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨23, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨25, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨27, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨29, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨30, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨32, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨33, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨36, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨37, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨39, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨40, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨41, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨45, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨46, [(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨47, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨66, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨67, [(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨68, [(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨69, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨70, [(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨71, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨72, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨73, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,314)]⟩,
  ⟨74, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,312)]⟩,
  ⟨75, [(216,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨76, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨77, [(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨78, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨80, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨81, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨82, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨83, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨84, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨85, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨86, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨87, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨88, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨89, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨90, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨91, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨92, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨93, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨94, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨95, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨97, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨103, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨104, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨105, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨106, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨107, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨109, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨110, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨111, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨112, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨113, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨115, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨119, [(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨120, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨133, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨135, [(190,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨136, [(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨137, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨140, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨141, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨142, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨143, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨144, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨145, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨146, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨147, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨148, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨149, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨150, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨151, [(262,264),(264,266)]⟩,
  ⟨152, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨155, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨156, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨157, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨158, [(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨159, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨160, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨162, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨163, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨164, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨165, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨166, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨167, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨168, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨169, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨170, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,258)]⟩,
  ⟨171, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨172, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨173, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨174, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨175, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨176, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨177, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨178, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨179, [(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨180, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨181, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨182, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨183, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨184, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨185, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨186, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨205, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨208, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨211, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨212, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨213, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨214, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨215, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨216, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨217, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨218, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨219, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨221, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨222, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨224, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨225, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨226, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨227, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨228, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨229, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨230, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨231, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨232, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨233, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨234, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨235, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨236, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨237, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨238, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨240, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨242, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 20 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨5, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨7, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390)]⟩,
  ⟨11, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨13, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨17, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨18, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨19, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨20, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨21, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨22, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨23, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨24, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨25, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨26, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨27, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨28, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨29, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨30, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨31, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨32, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨33, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨36, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302)]⟩,
  ⟨37, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨39, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨40, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨41, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨42, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨44, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨45, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨46, [(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨47, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨50, [(143,144),(144,145),(145,146),(146,147)]⟩,
  ⟨51, [(143,144),(144,145),(145,146)]⟩,
  ⟨52, [(143,144),(144,145),(145,146)]⟩,
  ⟨53, [(144,145),(145,146)]⟩,
  ⟨54, [(145,146)]⟩,
  ⟨66, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨67, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨68, [(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨69, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨70, [(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨71, [(232,234),(234,236),(236,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨72, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨73, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨75, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨76, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨77, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨78, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨79, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨80, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨81, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨82, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨83, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨84, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨85, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨86, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨87, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨88, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨89, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨90, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨91, [(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨92, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨93, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨94, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨95, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨97, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨104, [(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨105, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨106, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨107, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨108, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨110, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨111, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨112, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨113, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨114, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨115, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨116, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨117, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨118, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨120, [(174,176),(176,184),(184,192),(192,256)]⟩,
  ⟨121, [(174,176),(176,184),(184,192),(192,256),(256,258)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨123, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨124, [(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨125, [(176,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨129, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨130, [(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨132, [(188,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨133, [(190,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨134, [(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨135, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨139, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨140, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨141, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨142, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨143, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨144, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨145, [(218,220),(220,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨146, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨147, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨148, [(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨149, [(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨152, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨153, [(202,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨154, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨155, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨156, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨157, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨158, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨159, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨160, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨161, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨162, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨163, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨164, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨165, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨166, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨167, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨168, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨169, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨170, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨171, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨172, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨173, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨174, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨175, [(131,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨176, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨177, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨178, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨179, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨180, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨181, [(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218),(218,220)]⟩,
  ⟨182, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨183, [(137,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨184, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨185, [(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194)]⟩,
  ⟨186, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨205, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨208, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨209, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨211, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨212, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨213, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨214, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨215, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨216, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨217, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨219, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨221, [(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨222, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨224, [(103,104),(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨225, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨226, [(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨227, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨228, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨229, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨230, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨231, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨232, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨233, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨234, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨235, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨236, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨237, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨238, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨239, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨240, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨241, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨242, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨243, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨244, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨246, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨248, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨249, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 20 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,205),(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨1, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨3, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨4, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨5, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨6, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨7, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨8, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨9, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨10, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨11, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨12, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨13, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨14, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨15, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨16, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨17, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨18, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨19, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨20, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨21, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨22, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨23, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨24, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨25, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨26, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨27, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨28, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨29, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨30, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨31, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨32, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨33, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨34, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨35, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨36, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨37, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨38, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294)]⟩,
  ⟨39, [(184,185),(185,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨40, [(187,188),(188,190),(190,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨41, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨42, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨43, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨44, [(199,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨46, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨53, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156)]⟩,
  ⟨54, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158)]⟩,
  ⟨55, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159)]⟩,
  ⟨56, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160)]⟩,
  ⟨57, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160)]⟩,
  ⟨66, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨67, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨68, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨69, [(244,246),(246,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨70, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨71, [(233,234),(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨72, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨73, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨74, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨75, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨76, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨77, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨78, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨80, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨81, [(199,200),(200,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨82, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨83, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨84, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨85, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨86, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨87, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨88, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨89, [(195,196),(196,197),(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨90, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨91, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(199,200),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨93, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨94, [(203,204),(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨95, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨97, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(213,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,247)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236)]⟩,
  ⟨105, [(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209)]⟩,
  ⟨106, [(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214),(214,215)]⟩,
  ⟨107, [(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,218),(218,219)]⟩,
  ⟨108, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨109, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨110, [(179,180),(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨111, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨112, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨113, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨114, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨115, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨116, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨117, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨119, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨120, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨122, [(178,180),(180,184),(184,192),(192,256)]⟩,
  ⟨123, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨124, [(179,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨126, [(181,182),(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨128, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨131, [(190,192),(192,256),(256,264),(264,268)]⟩,
  ⟨132, [(191,192),(192,256),(256,264),(264,268)]⟩,
  ⟨133, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨134, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨135, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨136, [(199,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨138, [(203,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨139, [(205,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨140, [(207,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨141, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨142, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨143, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨144, [(217,218),(218,220),(220,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨145, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨146, [(223,224),(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨147, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨148, [(233,234),(234,235),(235,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨149, [(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249)]⟩,
  ⟨152, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,229)]⟩,
  ⟨153, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨154, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨155, [(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241),(241,242),(242,243)]⟩,
  ⟨156, [(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242),(242,244),(244,246),(246,247),(247,248)]⟩,
  ⟨157, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨158, [(171,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨159, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨160, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨161, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨162, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨163, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨164, [(148,149),(149,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨165, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨166, [(143,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨167, [(141,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨168, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨169, [(137,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨170, [(135,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨171, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨172, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨173, [(131,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨174, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨175, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨176, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨177, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨178, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,228),(228,230),(230,231)]⟩,
  ⟨179, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226),(226,227)]⟩,
  ⟨180, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨181, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨182, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,213)]⟩,
  ⟨183, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,207)]⟩,
  ⟨184, [(139,140),(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201)]⟩,
  ⟨185, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194)]⟩,
  ⟨186, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184)]⟩,
  ⟨203, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨204, [(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨205, [(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨206, [(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨207, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨208, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨212, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨214, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨215, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨216, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨217, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(129,130),(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨221, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨222, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨224, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨225, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨226, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨227, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨228, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨229, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨230, [(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨231, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨232, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨233, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨234, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨235, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨236, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨237, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨238, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨239, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨240, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨241, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨242, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨243, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨244, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨246, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨248, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨249, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨251, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨253, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨254, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨255, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 20 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨5, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396)]⟩,
  ⟨7, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨9, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨11, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨13, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨17, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨18, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨19, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨20, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨21, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨22, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨23, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨24, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨25, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨26, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨27, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨28, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨29, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨30, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨31, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨32, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨33, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨35, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨36, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨37, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨38, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨39, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨40, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨41, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨42, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨43, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨44, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨46, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨52, [(146,148),(148,150)]⟩,
  ⟨53, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨54, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨55, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨56, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨57, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨58, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨59, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨60, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨61, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨62, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨63, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨64, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨65, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨66, [(158,160),(160,162),(162,164),(164,166),(166,168),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨67, [(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨68, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨69, [(246,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨70, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨71, [(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨73, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨75, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨76, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨77, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨78, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨82, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨83, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨84, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨85, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨86, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨87, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨88, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨89, [(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨90, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨91, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨92, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,276),(276,280)]⟩,
  ⟨93, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨95, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨96, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨107, [(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨108, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨109, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨110, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨111, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨112, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨113, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨114, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨115, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨116, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨117, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨118, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨120, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨121, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨123, [(180,182),(182,184),(184,192),(192,256)]⟩,
  ⟨124, [(182,184),(184,192),(192,256),(256,258)]⟩,
  ⟨125, [(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨126, [(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨127, [(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨128, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨129, [(188,192),(192,256),(256,264)]⟩,
  ⟨130, [(190,192),(192,256),(256,264)]⟩,
  ⟨131, [(192,256),(256,264),(264,266)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨139, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨141, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨142, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨143, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨144, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨145, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨146, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨147, [(230,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨148, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨152, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨153, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨154, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨155, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨156, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨157, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨159, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨160, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨161, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨162, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨163, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨164, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨165, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨166, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨167, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨168, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨169, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨170, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨172, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨173, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨174, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨175, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨176, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨177, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨178, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨179, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨180, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨181, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨182, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨183, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210)]⟩,
  ⟨184, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨185, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198)]⟩,
  ⟨186, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨187, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨205, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨207, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨208, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨213, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨216, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨221, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨222, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨224, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨227, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨228, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨229, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨230, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨233, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨240, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨241, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨242, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨243, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨244, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨246, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨248, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 20 228 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404),(404,406)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404),(404,406)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨5, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨7, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨11, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨13, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨14, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨15, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨17, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨18, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨19, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨20, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨21, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨22, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨23, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨24, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨25, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨26, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨27, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨28, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨29, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨30, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨31, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨32, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨33, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨34, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨36, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨37, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨38, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨39, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨40, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨41, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨42, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨43, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨44, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨46, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨65, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨66, [(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨67, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨68, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨69, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨71, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨72, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨73, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨74, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨75, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨76, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨77, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨78, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨80, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨81, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨83, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨84, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨85, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨86, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨87, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨88, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨89, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨90, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨91, [(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨92, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨93, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨94, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨95, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨96, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨106, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨107, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨108, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨109, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨110, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨111, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨112, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨113, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨114, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨115, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨116, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨117, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨118, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨120, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨121, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨124, [(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨125, [(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨126, [(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨127, [(184,192),(192,256),(256,264)]⟩,
  ⟨128, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨129, [(188,192),(192,256),(256,264)]⟩,
  ⟨130, [(192,256),(256,264)]⟩,
  ⟨131, [(192,256),(256,264),(264,266)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨142, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨143, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨144, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨145, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨146, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨147, [(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨148, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨152, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨153, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨154, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨155, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨156, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨157, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨159, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨160, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨161, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨162, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨163, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨164, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨165, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨166, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨167, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨168, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨169, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨170, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨171, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨173, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨174, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨175, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨176, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨177, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨178, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨179, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨180, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨181, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨182, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210)]⟩,
  ⟨183, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨184, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198)]⟩,
  ⟨185, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨186, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨205, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨206, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨207, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨208, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨210, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨213, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨215, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨216, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨220, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨221, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨222, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨224, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨227, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨228, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨229, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨230, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨231, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨233, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨234, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨238, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨240, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨241, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨242, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨243, [(47,48),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨244, [(46,47),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(40,41),(41,42),(42,44),(44,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(40,41),(41,42),(42,44),(44,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 20 236 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨5, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨7, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨11, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨13, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨17, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨18, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨19, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨20, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨21, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨22, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨23, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨24, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨25, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨26, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨27, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨28, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨29, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨30, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨31, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨32, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨33, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨34, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨35, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨36, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨37, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨38, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨39, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨40, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨41, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨43, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨46, [(208,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨47, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨48, [(220,224),(224,228),(228,230)]⟩,
  ⟨64, [(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨65, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨66, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨67, [(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨68, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨69, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨70, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨73, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨76, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨77, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨78, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨80, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨81, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨82, [(188,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨83, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨84, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨85, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨87, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨88, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨89, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨90, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨91, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨92, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨93, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨94, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨97, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨101, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨102, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨103, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨104, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨105, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨106, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨107, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨108, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨110, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨111, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(162,164),(164,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨117, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨118, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨119, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨120, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨126, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨131, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨132, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨133, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨134, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨135, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨137, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨139, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨140, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨141, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨142, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨143, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨144, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨145, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨146, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨147, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨148, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨149, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨150, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨155, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨156, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨157, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨158, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨160, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨161, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨162, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨163, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨164, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨165, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨166, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨167, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨169, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨170, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨171, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨172, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨173, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨174, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨175, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨176, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨177, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨178, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨179, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨180, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨181, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,210)]⟩,
  ⟨182, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨183, [(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨184, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,240)]⟩,
  ⟨206, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨208, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨211, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨212, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨213, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨214, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨215, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨216, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨217, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨218, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨221, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨222, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨223, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨225, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨226, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨227, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨236, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨237, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨238, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨241, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨243, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨244, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 20 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨13, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨14, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨17, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨18, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨19, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨20, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨21, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨22, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨23, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨24, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨25, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨26, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨27, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨28, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨29, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨30, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨31, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨32, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨33, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨34, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨35, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨36, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨37, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨38, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨39, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨40, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨41, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨46, [(208,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨47, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨64, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨65, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨66, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨67, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨68, [(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨69, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨71, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨73, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨74, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨75, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨76, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨77, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨78, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨81, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨82, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨83, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨84, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨85, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨86, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨87, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨88, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨89, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨90, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨91, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨92, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨93, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨94, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨97, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨102, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨103, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨104, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,218)]⟩,
  ⟨105, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨106, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨107, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨108, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨109, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨111, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨114, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨116, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨118, [(168,170),(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨119, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨120, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272)]⟩,
  ⟨127, [(176,192),(192,256),(256,272)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨132, [(186,188),(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨134, [(190,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨135, [(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨136, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨138, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨140, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨141, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨142, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨143, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨144, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨145, [(218,220),(220,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨146, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨147, [(224,226),(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨148, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨149, [(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,198),(198,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨155, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨156, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244),(244,246)]⟩,
  ⟨157, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨158, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨160, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨162, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨163, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨164, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨165, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨166, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨167, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨168, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨169, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨170, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨171, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨172, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨173, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨174, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨175, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨176, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨177, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨178, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨179, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨180, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨181, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨182, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨183, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194)]⟩,
  ⟨184, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨208, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨211, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨212, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨213, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨214, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨215, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨216, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨217, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨220, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨221, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨222, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨223, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨224, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨225, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨226, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨227, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨229, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨230, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨232, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨233, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨235, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨236, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨237, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 20 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨5, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨8, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨10, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨11, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386)]⟩,
  ⟨13, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨14, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨15, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨16, [(160,161),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨17, [(159,160),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨18, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨19, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨20, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨21, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨22, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨23, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨24, [(159,160),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨25, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨26, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨27, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨28, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨29, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨30, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨31, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨32, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨33, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨34, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨35, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨36, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨37, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨39, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨40, [(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨41, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨42, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨44, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨46, [(206,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨47, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨64, [(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨65, [(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨66, [(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨67, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨68, [(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨69, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨71, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨72, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨73, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨74, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨75, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨76, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨78, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨79, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨80, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨82, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨83, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨84, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨85, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨86, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨87, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨88, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨89, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨90, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨91, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨93, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨94, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨97, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨103, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨104, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨105, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨106, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨107, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨108, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨109, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨110, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨111, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨112, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨114, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨115, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨116, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨118, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(172,174),(174,176),(176,184),(184,192),(192,256)]⟩,
  ⟨120, [(172,174),(174,176),(176,192),(192,256),(256,258)]⟩,
  ⟨121, [(172,174),(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨123, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨124, [(174,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨125, [(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨128, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨129, [(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨131, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨132, [(190,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨133, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨140, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨141, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨142, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨143, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨144, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨145, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨146, [(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨147, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨148, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,198),(198,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨155, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨156, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨157, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨158, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨160, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨162, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨163, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨164, [(151,152),(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨165, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨166, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨167, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨168, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨169, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨170, [(139,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨171, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨172, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨173, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨174, [(135,136),(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨175, [(135,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨176, [(135,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨177, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨178, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨179, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218),(218,220)]⟩,
  ⟨180, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨181, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨182, [(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨183, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨184, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨205, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨208, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨209, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨212, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨214, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨215, [(143,144),(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨216, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨217, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨220, [(119,120),(120,121),(121,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨221, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨222, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨223, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨224, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨225, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨226, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨227, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨228, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨229, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨230, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨231, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨232, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨233, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨234, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨235, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨236, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨237, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨238, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨239, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨240, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨241, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨245, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 20 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,205),(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨1, [(199,200),(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨2, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨3, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨4, [(186,187),(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨5, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨6, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨7, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨8, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨9, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨10, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨11, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390)]⟩,
  ⟨12, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨13, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386)]⟩,
  ⟨14, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨15, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨16, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨17, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨18, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374)]⟩,
  ⟨19, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨20, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨21, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨22, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨23, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨24, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨25, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨26, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨27, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨28, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨29, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨30, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨31, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨32, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨33, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨34, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨35, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨36, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨37, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨38, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨39, [(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨40, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨41, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨42, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨43, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨44, [(198,199),(199,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨45, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨46, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨47, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(217,218),(218,220),(220,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨64, [(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨65, [(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨66, [(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨67, [(244,246),(246,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨68, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318)]⟩,
  ⟨69, [(233,234),(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨70, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨71, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨72, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨73, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨74, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨75, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨76, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨77, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨78, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨79, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨80, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨81, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨83, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨84, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨85, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨86, [(186,187),(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨87, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨88, [(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨89, [(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨90, [(190,191),(191,192),(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨91, [(193,194),(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨93, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨95, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨96, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236)]⟩,
  ⟨103, [(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199)]⟩,
  ⟨104, [(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,205),(205,206),(206,207),(207,208),(208,209)]⟩,
  ⟨105, [(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,215)]⟩,
  ⟨106, [(177,178),(178,179),(179,180),(180,181),(181,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219),(219,220)]⟩,
  ⟨107, [(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,223)]⟩,
  ⟨108, [(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨110, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨111, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨112, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨113, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨114, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨115, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨116, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨117, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨118, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨119, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨121, [(176,178),(178,180),(180,184),(184,192),(192,256)]⟩,
  ⟨122, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨123, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨124, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨125, [(179,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨126, [(181,182),(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨128, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨129, [(187,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨130, [(189,190),(190,192),(192,256),(256,264),(264,266)]⟩,
  ⟨131, [(191,192),(192,256),(256,264),(264,266)]⟩,
  ⟨132, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨133, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨139, [(207,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨140, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨141, [(211,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨142, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨143, [(217,218),(218,220),(220,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨144, [(219,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨145, [(223,224),(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨146, [(226,227),(227,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨147, [(231,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨148, [(238,239),(239,240),(240,241),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨152, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,229)]⟩,
  ⟨153, [(201,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,233),(233,234)]⟩,
  ⟨154, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨155, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨156, [(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨157, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨158, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨159, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨160, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨161, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨162, [(156,157),(157,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨163, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨164, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨165, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨166, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨167, [(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨168, [(141,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨169, [(139,140),(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨170, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨171, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨172, [(135,136),(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨173, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨174, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨175, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨176, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,224),(224,228),(228,230),(230,231)]⟩,
  ⟨177, [(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226),(226,227)]⟩,
  ⟨178, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨179, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨180, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,213)]⟩,
  ⟨181, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,207)]⟩,
  ⟨182, [(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201)]⟩,
  ⟨183, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193)]⟩,
  ⟨184, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183)]⟩,
  ⟨203, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨204, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨205, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨208, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨212, [(155,156),(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨213, [(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨216, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨220, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨221, [(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨222, [(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨223, [(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨224, [(99,100),(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨225, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨226, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨227, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨228, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨229, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨230, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨231, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨232, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨233, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨234, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨235, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨236, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨237, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨238, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨239, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨240, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨241, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨244, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨245, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨248, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨253, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨254, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨255, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 20 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups10 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,205),(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404),(404,406)]⟩,
  ⟨1, [(199,200),(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨2, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨3, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨4, [(186,187),(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨5, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨6, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨7, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨8, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨9, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨10, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨11, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨12, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390)]⟩,
  ⟨13, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,389),(389,390)]⟩,
  ⟨14, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,387),(387,388),(388,389)]⟩,
  ⟨15, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,385),(385,386),(386,387)]⟩,
  ⟨16, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382),(382,383),(383,384)]⟩,
  ⟨17, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,381),(381,382)]⟩,
  ⟨18, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,377),(377,378),(378,379)]⟩,
  ⟨19, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374),(374,375),(375,376)]⟩,
  ⟨20, [(161,162),(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,373)]⟩,
  ⟨21, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,369),(369,370)]⟩,
  ⟨22, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,365),(365,366),(366,367)]⟩,
  ⟨23, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,363),(363,364)]⟩,
  ⟨24, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,359),(359,360)]⟩,
  ⟨25, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,355),(355,356)]⟩,
  ⟨26, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,351),(351,352)]⟩,
  ⟨27, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,345),(345,346),(346,347)]⟩,
  ⟨28, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,341),(341,342),(342,343)]⟩,
  ⟨29, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,337),(337,338)]⟩,
  ⟨30, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,331),(331,332),(332,333)]⟩,
  ⟨31, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,327),(327,328)]⟩,
  ⟨32, [(173,174),(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,321),(321,322),(322,323)]⟩,
  ⟨33, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,317),(317,318)]⟩,
  ⟨34, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,313),(313,314)]⟩,
  ⟨35, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,302),(302,304),(304,306),(306,307),(307,308),(308,309),(309,310)]⟩,
  ⟨36, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,303),(303,304),(304,305)]⟩,
  ⟨37, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298),(298,299),(299,300),(300,301)]⟩,
  ⟨38, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295),(295,296)]⟩,
  ⟨39, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨40, [(187,188),(188,190),(190,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨41, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨42, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨43, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨44, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264),(264,265)]⟩,
  ⟨45, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259)]⟩,
  ⟨46, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252),(252,253)]⟩,
  ⟨47, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245)]⟩,
  ⟨48, [(217,218),(218,220),(220,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨63, [(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294)]⟩,
  ⟨64, [(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,305),(305,306)]⟩,
  ⟨65, [(258,259),(259,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,311),(311,312)]⟩,
  ⟨66, [(251,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,315),(315,316)]⟩,
  ⟨67, [(244,245),(245,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,319)]⟩,
  ⟨68, [(239,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318),(318,320),(320,321)]⟩,
  ⟨69, [(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,323)]⟩,
  ⟨70, [(229,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,323),(323,324)]⟩,
  ⟨71, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324),(324,325)]⟩,
  ⟨72, [(221,222),(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,325),(325,326)]⟩,
  ⟨73, [(217,218),(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,325),(325,326)]⟩,
  ⟨74, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨75, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,325),(325,326)]⟩,
  ⟨76, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324),(324,325)]⟩,
  ⟨77, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨78, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,323)]⟩,
  ⟨79, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,321),(321,322)]⟩,
  ⟨80, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨81, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨82, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨83, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨84, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,311),(311,312)]⟩,
  ⟨85, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,309)]⟩,
  ⟨86, [(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨87, [(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,303)]⟩,
  ⟨88, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨89, [(191,192),(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297)]⟩,
  ⟨90, [(193,194),(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292),(292,293)]⟩,
  ⟨91, [(195,196),(196,197),(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨92, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨93, [(199,200),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨94, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨95, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨96, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨98, [(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236),(236,237)]⟩,
  ⟨105, [(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208)]⟩,
  ⟨106, [(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨107, [(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,217),(217,218)]⟩,
  ⟨108, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,221)]⟩,
  ⟨109, [(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨110, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨111, [(179,180),(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨112, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨113, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨114, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨115, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨116, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨117, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨118, [(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨119, [(180,181),(181,182),(182,184),(184,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨120, [(180,181),(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨121, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨123, [(181,182),(182,184),(184,192),(192,256)]⟩,
  ⟨124, [(182,184),(184,192),(192,256),(256,258)]⟩,
  ⟨125, [(183,184),(184,192),(192,256),(256,258),(258,259)]⟩,
  ⟨126, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,261)]⟩,
  ⟨127, [(187,188),(188,192),(192,256),(256,260),(260,261)]⟩,
  ⟨128, [(189,190),(190,192),(192,256),(256,260),(260,262)]⟩,
  ⟨129, [(191,192),(192,256),(256,260),(260,262)]⟩,
  ⟨130, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨131, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨132, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨133, [(199,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨134, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265)]⟩,
  ⟨135, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨137, [(206,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨138, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨140, [(213,214),(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,267)]⟩,
  ⟨141, [(215,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267)]⟩,
  ⟨142, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨144, [(223,224),(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,263),(263,264),(264,265),(265,266)]⟩,
  ⟨145, [(227,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264),(264,265)]⟩,
  ⟨146, [(231,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262),(262,263)]⟩,
  ⟨147, [(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,244),(244,246),(246,248),(248,250),(250,251),(251,252),(252,253),(253,254),(254,255),(255,256),(256,257),(257,258),(258,259),(259,260),(260,261)]⟩,
  ⟨148, [(248,249),(249,250),(250,251),(251,252),(252,253),(253,254),(254,255)]⟩,
  ⟨152, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,229)]⟩,
  ⟨153, [(201,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨154, [(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨155, [(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨156, [(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨157, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨158, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250),(250,251)]⟩,
  ⟨159, [(166,167),(167,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨160, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252),(252,254),(254,255),(255,256),(256,257)]⟩,
  ⟨161, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256),(256,257),(257,258),(258,259)]⟩,
  ⟨162, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨163, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨164, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260)]⟩,
  ⟨165, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260)]⟩,
  ⟨166, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259)]⟩,
  ⟨167, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨168, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨169, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨170, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨171, [(135,136),(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨172, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨173, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨174, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨175, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨176, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨177, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨178, [(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨179, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,217)]⟩,
  ⟨180, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨181, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨182, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,199),(199,200)]⟩,
  ⟨183, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,191),(191,192)]⟩,
  ⟨184, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181),(181,182)]⟩,
  ⟨203, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨204, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨205, [(193,194),(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨206, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨207, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨208, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨209, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨210, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨211, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,258),(258,260),(260,261)]⟩,
  ⟨212, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨213, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨214, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨215, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨216, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨217, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨218, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨219, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨220, [(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨221, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨222, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨223, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨224, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨225, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨226, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨227, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨228, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨229, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨230, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨231, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨232, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨233, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨234, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨235, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨236, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282),(282,283)]⟩,
  ⟨237, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨238, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨239, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨240, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨241, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨242, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨243, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨244, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨245, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨247, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259),(259,260)]⟩,
  ⟨248, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨249, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨250, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨251, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨253, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨254, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨255, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds10 : cellGroups10.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 20 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted10 : bandsSorted (flattenGroups cellGroups10) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount10 : 25992 ≤ countBands (flattenGroups cellGroups10) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((240:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((77824:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((81920:ℝ)/65536)
      · have hL2 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 232 4 8 77824 81920 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : f ≤ ((86016:ℝ)/65536)
        · have hL3 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 20 232 4 8 81920 86016 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
        · have hR3 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 20 232 4 8 86016 90112 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 232 4 8 90112 94208 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((232:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((232:ℝ)*(Real.pi/512)) := ⟨hL0.1,hcut3⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 228| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 20 228 4 4 94208 98304 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : β ∈ Icc ((232:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 236| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 20 236 4 4 94208 98304 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
  · have hR0 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((86016:ℝ)/65536)
    · have hL1 : f ∈ Icc ((77824:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((81920:ℝ)/65536)
      · have hL2 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 248 4 8 77824 81920 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 20 248 4 8 81920 86016 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
    · have hR1 : f ∈ Icc ((86016:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((90112:ℝ)/65536)
      · have hL2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 248 4 8 86016 90112 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
      · have hR2 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((94208:ℝ)/65536)
        · have hL3 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 248| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 20 248 4 8 90112 94208 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
        · have hR3 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 248| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 20 248 4 8 94208 98304 α β f A B F cellGroups10 cellBounds10 cellSorted10 cellCount10
