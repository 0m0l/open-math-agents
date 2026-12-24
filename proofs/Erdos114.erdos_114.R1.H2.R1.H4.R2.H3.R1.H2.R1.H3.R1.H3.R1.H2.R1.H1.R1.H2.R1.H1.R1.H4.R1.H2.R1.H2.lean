import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
  ⟨0, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨1, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨2, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨3, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨4, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨5, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨6, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨7, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨8, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨9, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374),(374,376)]⟩,
  ⟨10, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨11, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨12, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨13, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨14, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨15, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨16, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨17, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨18, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨19, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨20, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨21, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨22, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨23, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨24, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨25, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨26, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨27, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,299),(299,300)]⟩,
  ⟨28, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨29, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨30, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨31, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284)]⟩,
  ⟨32, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280)]⟩,
  ⟨33, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨34, [(187,188),(188,190),(190,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨35, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨36, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨37, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨38, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨39, [(198,199),(199,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨40, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨41, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243),(243,244)]⟩,
  ⟨42, [(211,212),(212,213),(213,214),(214,216),(216,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨48, [(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299)]⟩,
  ⟨49, [(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨50, [(266,267),(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨51, [(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨52, [(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨53, [(247,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨54, [(242,243),(243,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨55, [(237,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨56, [(233,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨57, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨58, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨59, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨60, [(216,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨61, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨64, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨65, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨66, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨67, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨68, [(191,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨69, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨70, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨71, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨72, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨73, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨74, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨75, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨76, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨77, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨78, [(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨79, [(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨80, [(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨81, [(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨82, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨83, [(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨84, [(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,299)]⟩,
  ⟨85, [(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295)]⟩,
  ⟨86, [(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨87, [(192,193),(193,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,285),(285,286)]⟩,
  ⟨88, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨89, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨90, [(203,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨91, [(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨92, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,253)]⟩,
  ⟨93, [(215,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,243)]⟩,
  ⟨96, [(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188)]⟩,
  ⟨97, [(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198)]⟩,
  ⟨98, [(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206)]⟩,
  ⟨99, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,211),(211,212)]⟩,
  ⟨100, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,215),(215,216)]⟩,
  ⟨101, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219),(219,220)]⟩,
  ⟨102, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨103, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨104, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨106, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨107, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨108, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨109, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨110, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨111, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨112, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨113, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨114, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨115, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨116, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨117, [(173,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨118, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨119, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨120, [(179,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨121, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨122, [(183,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨123, [(185,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨124, [(187,188),(188,192),(192,224),(224,240),(240,256)]⟩,
  ⟨125, [(189,190),(190,192),(192,224),(224,256),(256,257)]⟩,
  ⟨126, [(191,192),(192,224),(224,256),(256,257)]⟩,
  ⟨127, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,257),(257,258)]⟩,
  ⟨128, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,258)]⟩,
  ⟨129, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨130, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨131, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨132, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨133, [(207,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨134, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨135, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨136, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨137, [(217,218),(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254),(254,255)]⟩,
  ⟨138, [(220,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250),(250,251),(251,252),(252,253)]⟩,
  ⟨139, [(224,228),(228,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,249),(249,250),(250,251),(251,252)]⟩,
  ⟨140, [(228,229),(229,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,245),(245,246),(246,247),(247,248),(248,249)]⟩,
  ⟨141, [(235,236),(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244)]⟩,
  ⟨147, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨148, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,233)]⟩,
  ⟨149, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,216),(216,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨150, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨151, [(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨152, [(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240),(240,241),(241,242)]⟩,
  ⟨153, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,243)]⟩,
  ⟨154, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨155, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨156, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨157, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨158, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,232),(232,240),(240,241),(241,242)]⟩,
  ⟨159, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨160, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨162, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨163, [(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,226),(226,227)]⟩,
  ⟨164, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨165, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨166, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨167, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,205)]⟩,
  ⟨168, [(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194),(194,195)]⟩,
  ⟨198, [(204,205),(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨199, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,241),(241,242)]⟩,
  ⟨200, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨201, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨202, [(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨203, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨204, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨205, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨206, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,261),(261,262)]⟩,
  ⟨207, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨208, [(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨209, [(136,137),(137,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨210, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,269),(269,270),(270,271)]⟩,
  ⟨211, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨212, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275)]⟩,
  ⟨213, [(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277)]⟩,
  ⟨214, [(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278),(278,279),(279,280)]⟩,
  ⟨215, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨216, [(103,104),(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284)]⟩,
  ⟨217, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨218, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288)]⟩,
  ⟨219, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289),(289,290)]⟩,
  ⟨220, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨221, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292)]⟩,
  ⟨222, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨223, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292)]⟩,
  ⟨224, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292)]⟩,
  ⟨225, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292)]⟩,
  ⟨226, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨227, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨228, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨229, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨230, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨231, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨232, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨233, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨234, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨235, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨236, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨237, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨238, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨239, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨240, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨241, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨242, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨243, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨245, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨247, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨248, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨249, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨250, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨251, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨252, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨253, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨254, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260),(260,261)]⟩,
  ⟨255, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 76 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨1, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨2, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨3, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨4, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨5, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨6, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨7, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨8, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨9, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨10, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨11, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨12, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨13, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨14, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨15, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨16, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨17, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨18, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨19, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨20, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨21, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨22, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨23, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨24, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨26, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨27, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨28, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨29, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨31, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨32, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨33, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨34, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨35, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨36, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨37, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨38, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨39, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨40, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨41, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨49, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨50, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨51, [(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨52, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨53, [(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨54, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨55, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨56, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨57, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨58, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨59, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨60, [(218,220),(220,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨61, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨62, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨66, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨67, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨69, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨70, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨71, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨72, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨73, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨75, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨76, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨77, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨78, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨79, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨80, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨82, [(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨83, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨84, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨87, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨89, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,266),(266,268)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨92, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨99, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨100, [(169,170),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨101, [(168,169),(169,170),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨102, [(168,169),(169,170),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨103, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨104, [(168,169),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨105, [(168,169),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨106, [(168,169),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨107, [(168,169),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨108, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨109, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨111, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨113, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨115, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨118, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨123, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨124, [(188,190),(190,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨125, [(190,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨126, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨127, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨129, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨130, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨131, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨132, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨133, [(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨134, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨135, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨136, [(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨137, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨138, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨139, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨140, [(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246)]⟩,
  ⟨147, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨148, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨149, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨150, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨151, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨152, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨153, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨154, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨155, [(168,169),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨156, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨157, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨158, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨159, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨160, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨161, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨162, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨163, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨164, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨165, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨166, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨167, [(160,161),(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨168, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨169, [(168,169),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨198, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨199, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨200, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨201, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨202, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨203, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨204, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨205, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨206, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨207, [(143,144),(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨208, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨209, [(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨210, [(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨211, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨212, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨213, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨214, [(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨215, [(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨216, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨217, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨218, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨219, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨220, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨221, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨222, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨223, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨225, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨226, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨227, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨229, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨230, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨231, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨232, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨233, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨234, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨235, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨236, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨237, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨238, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨239, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨240, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨241, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨242, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨243, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨245, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨247, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨248, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨249, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨250, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨251, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨252, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨254, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨255, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 76 260 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨1, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨2, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨3, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨4, [(171,172),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨5, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨6, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨7, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨8, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨9, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨10, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨11, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨12, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨13, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨14, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨15, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨16, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨17, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨18, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨19, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨20, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨21, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨23, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨24, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨26, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨27, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨28, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨29, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨31, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨32, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨33, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨34, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨35, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨36, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨37, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨38, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨39, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨40, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨41, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨48, [(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨49, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨50, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨51, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨52, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨53, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨54, [(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨55, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨56, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨57, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨58, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨59, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨60, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨61, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨64, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨65, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨66, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨67, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨68, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨69, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨70, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨71, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨72, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨73, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨74, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨75, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨76, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨77, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨78, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨79, [(171,172),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(171,172),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨82, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨83, [(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨84, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨85, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨87, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨89, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨92, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨98, [(170,171),(171,172),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨99, [(169,170),(170,171),(171,172),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨100, [(168,169),(169,170),(170,171),(171,172),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨101, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨102, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨103, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨104, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨105, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨106, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨107, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨108, [(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨109, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨111, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨113, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨115, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨119, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨120, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨121, [(184,186),(186,188),(188,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨122, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨123, [(188,190),(190,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨124, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨125, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨128, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨129, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨131, [(206,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨133, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨134, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨135, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨136, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨137, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248)]⟩,
  ⟨138, [(224,226),(226,228),(228,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨139, [(230,232),(232,234),(234,236),(236,238),(238,240)]⟩,
  ⟨147, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨148, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨149, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨150, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨151, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨152, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨153, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨154, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨155, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨156, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨157, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨158, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨159, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨160, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨161, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨162, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨163, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨164, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨165, [(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨166, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨167, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨168, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨180, [(274,276),(276,278)]⟩,
  ⟨181, [(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨182, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨183, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨184, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨185, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨186, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨187, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨188, [(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨198, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨199, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨200, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨201, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨202, [(170,171),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨203, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨204, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨205, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨206, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨207, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨208, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨209, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨210, [(127,128),(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨211, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨212, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨213, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨214, [(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨215, [(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨216, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨217, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨218, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨219, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨220, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨221, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨222, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨223, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨225, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨226, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨227, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨229, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨230, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨231, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨232, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨233, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨234, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨235, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨236, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨237, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨238, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨239, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨240, [(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨242, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨243, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨245, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨247, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨248, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨249, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,232),(232,234)]⟩,
  ⟨250, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨251, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨252, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨254, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨255, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 76 268 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨1, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨2, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨3, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨4, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨5, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨6, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨10, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨11, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨12, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨13, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨14, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨15, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨16, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨17, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨18, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨19, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨20, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨24, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨28, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨29, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨30, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨31, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨32, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨33, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨34, [(188,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨35, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨36, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨37, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨38, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨39, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨40, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨41, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨47, [(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨48, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨49, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨50, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨51, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨52, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨53, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨54, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨55, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨56, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨57, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨58, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨59, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨60, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨61, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨64, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨65, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨66, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨67, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨68, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨69, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨70, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨71, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨72, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨73, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨74, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨75, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨76, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨77, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨78, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨79, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨80, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨81, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨82, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨83, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨84, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨85, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨86, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨87, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨92, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨97, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨98, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨99, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨100, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨101, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨102, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨103, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨104, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨106, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨107, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨108, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨110, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨112, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨115, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨119, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨120, [(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨122, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨123, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨124, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨128, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨130, [(206,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨131, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨133, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨134, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨135, [(220,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨136, [(224,228),(228,232),(232,236),(236,238),(238,240)]⟩,
  ⟨137, [(232,234)]⟩,
  ⟨147, [(210,212),(212,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(202,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨150, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨151, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨152, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨155, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨156, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨157, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨159, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨160, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨161, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨162, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨163, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨164, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨165, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨170, [(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨171, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨172, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨173, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨174, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨175, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨176, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨177, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨178, [(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨179, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨180, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨181, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨182, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨183, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨184, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨185, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨186, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨187, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨188, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨189, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨190, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨191, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨192, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨193, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨194, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨195, [(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨196, [(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨197, [(298,300),(300,302),(302,304)]⟩,
  ⟨198, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨199, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨200, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨203, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨204, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨205, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨206, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨207, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨208, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨209, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨210, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨211, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨212, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨213, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨214, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨215, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨216, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨217, [(98,99),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨218, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨219, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨220, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨221, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨222, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨223, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨224, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨225, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨226, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨227, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨229, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨230, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨231, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨232, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨233, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨234, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨235, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨236, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨237, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨238, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨239, [(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨240, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨242, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨244, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨245, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨246, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨247, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨248, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨249, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨251, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨252, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨253, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨254, [(51,52),(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨255, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 76 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨1, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨2, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨3, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨4, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨5, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨6, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨7, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨8, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨9, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374),(374,376)]⟩,
  ⟨10, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨11, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨12, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨13, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨14, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨15, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨16, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨17, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨18, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨19, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨20, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨21, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨22, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨23, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨24, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨25, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨26, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨27, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨28, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨29, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨30, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,283)]⟩,
  ⟨31, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨32, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨33, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨34, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨35, [(186,187),(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨36, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262),(262,263)]⟩,
  ⟨37, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨38, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨39, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨40, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨41, [(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243)]⟩,
  ⟨42, [(210,211),(211,212),(212,214),(214,216),(216,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨47, [(280,281),(281,282),(282,283),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨48, [(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨49, [(264,265),(265,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨50, [(258,259),(259,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨51, [(252,253),(253,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨52, [(246,247),(247,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨53, [(241,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨54, [(236,237),(237,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨55, [(232,234),(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨56, [(227,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨57, [(223,224),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨58, [(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨59, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨60, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨61, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨62, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨63, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨64, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨65, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨66, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨67, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨68, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨69, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨70, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨71, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨72, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨73, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨74, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨75, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨76, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨77, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨78, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨79, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨82, [(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨83, [(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨86, [(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨87, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,281),(281,282)]⟩,
  ⟨89, [(199,200),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨90, [(203,204),(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨91, [(206,207),(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨92, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨93, [(215,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243),(243,244)]⟩,
  ⟨97, [(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191)]⟩,
  ⟨98, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201)]⟩,
  ⟨99, [(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,205),(205,206),(206,207)]⟩,
  ⟨100, [(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,211),(211,212)]⟩,
  ⟨101, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,215),(215,216)]⟩,
  ⟨102, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨103, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,220),(220,221)]⟩,
  ⟨104, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨105, [(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨106, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨107, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,229)]⟩,
  ⟨108, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨109, [(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,233)]⟩,
  ⟨110, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨111, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨112, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨113, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨114, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨115, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨116, [(179,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨117, [(181,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨118, [(182,183),(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(185,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨120, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨121, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨122, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨123, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨124, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨125, [(199,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨126, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨128, [(207,208),(208,224),(224,240),(240,244)]⟩,
  ⟨129, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨130, [(212,216),(216,224),(224,232),(232,240),(240,242),(242,243)]⟩,
  ⟨131, [(215,216),(216,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨133, [(222,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,239)]⟩,
  ⟨134, [(227,228),(228,229),(229,230),(230,232),(232,233),(233,234),(234,235)]⟩,
  ⟨147, [(208,209),(209,210),(210,212),(212,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(201,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,233)]⟩,
  ⟨149, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨150, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨151, [(186,187),(187,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨152, [(182,183),(183,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨153, [(179,180),(180,182),(182,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨154, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨155, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨156, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨157, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨158, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨159, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨160, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨161, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨162, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,221)]⟩,
  ⟨163, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨164, [(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨165, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,203)]⟩,
  ⟨166, [(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190)]⟩,
  ⟨169, [(260,261),(261,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272)]⟩,
  ⟨170, [(257,258),(258,259),(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277)]⟩,
  ⟨171, [(256,257),(257,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280)]⟩,
  ⟨172, [(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨173, [(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,283)]⟩,
  ⟨174, [(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨175, [(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨176, [(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨177, [(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨178, [(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨179, [(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨180, [(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨181, [(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨182, [(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨183, [(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨184, [(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨185, [(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨186, [(260,261),(261,262),(262,263),(263,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨187, [(262,263),(263,264),(264,265),(265,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨188, [(264,265),(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨189, [(266,267),(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨190, [(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨191, [(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨192, [(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨193, [(278,279),(279,280),(280,281),(281,282),(282,283),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨198, [(203,204),(204,205),(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨199, [(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,241),(241,242)]⟩,
  ⟨200, [(184,185),(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨201, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨202, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨203, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨204, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨205, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260),(260,261)]⟩,
  ⟨206, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨207, [(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨208, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨209, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨210, [(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨211, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨212, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨213, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨214, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨215, [(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨216, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨217, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨218, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨219, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨220, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨221, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨222, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨223, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨225, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨226, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨227, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨229, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨230, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨231, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨232, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨233, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨234, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨235, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨236, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨237, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨238, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨239, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨240, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260),(260,261)]⟩,
  ⟨241, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨242, [(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨243, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨244, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨245, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨246, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨247, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨248, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215),(215,216)]⟩,
  ⟨249, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,232),(232,233),(233,234)]⟩,
  ⟨250, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨251, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨252, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨253, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨254, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨255, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,263)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 76 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨9, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨10, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨11, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨16, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨17, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨18, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨19, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨20, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨21, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨24, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨25, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨28, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨29, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨31, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨32, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨33, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨34, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨35, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨36, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨37, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨38, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨39, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨40, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨41, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨45, [(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨46, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨47, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨48, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨49, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨50, [(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨51, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨52, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨53, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨54, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨55, [(224,226),(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨56, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(218,220),(220,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨64, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨65, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨66, [(188,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨67, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨69, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨70, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨71, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨72, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨73, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨74, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨75, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨77, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨78, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨79, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨82, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨83, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨86, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨87, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨92, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨97, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨98, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨99, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨100, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨101, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨102, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨103, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨104, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨106, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨107, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨108, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨109, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨111, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨114, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨115, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨116, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨117, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨118, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨120, [(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨121, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨123, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨124, [(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨125, [(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨126, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨127, [(208,224),(224,240)]⟩,
  ⟨128, [(210,212),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨129, [(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨130, [(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨131, [(222,224),(224,228),(228,230),(230,232)]⟩,
  ⟨147, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨150, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨151, [(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨152, [(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨154, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨155, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨157, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨158, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨159, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨160, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨161, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨162, [(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨163, [(188,190),(190,192),(192,194),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨164, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨165, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨166, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨167, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨168, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨169, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨170, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨171, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨172, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨173, [(238,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨174, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨175, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨176, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨177, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨178, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨179, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨180, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨181, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨182, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨183, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨184, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨185, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨186, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨187, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨188, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨189, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨190, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨191, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨192, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨193, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨194, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨195, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300)]⟩,
  ⟨196, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨197, [(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨198, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(294,296),(296,298)]⟩,
  ⟨199, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨200, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨203, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨204, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨205, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨206, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨207, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨208, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨209, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨210, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨211, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨212, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨213, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨214, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨215, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨216, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨217, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨218, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨219, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨220, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨221, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨222, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨223, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨224, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨225, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨226, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨227, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨228, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨230, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨232, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨235, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨236, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨237, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨239, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨240, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨241, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨244, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨245, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨246, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨247, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨248, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨251, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨253, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,258),(258,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 76 296 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,190),(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨2, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨4, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376)]⟩,
  ⟨5, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨6, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨7, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨8, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨9, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨10, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨11, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨12, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨13, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨17, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨18, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨19, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨20, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨21, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨24, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨27, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨28, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨29, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨30, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨31, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨32, [(180,182),(182,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨33, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨34, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨35, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨36, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨37, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨39, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨40, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨41, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨45, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨46, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨47, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨48, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨49, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨50, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨51, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨52, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨53, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨54, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨55, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨59, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨60, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨61, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨62, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨63, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨64, [(190,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨65, [(188,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨66, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨67, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨70, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨71, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨72, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨74, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨75, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨77, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨78, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨79, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨82, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨83, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨87, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨88, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨92, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨97, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨98, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨99, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨100, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨101, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨102, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨103, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨104, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨105, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨106, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨107, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨108, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨109, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨110, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨111, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨113, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨114, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨116, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨117, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨118, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨119, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨120, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨121, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨122, [(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨123, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨124, [(212,214),(214,216),(216,224),(224,228)]⟩,
  ⟨147, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨150, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨151, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨154, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨155, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨156, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨157, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,212),(212,216),(216,218),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258)]⟩,
  ⟨158, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(238,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨159, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨160, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(232,234),(234,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨161, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨162, [(230,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨163, [(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276)]⟩,
  ⟨164, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨165, [(228,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨166, [(228,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨167, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨168, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨169, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨170, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨171, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨172, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨173, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨174, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨175, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨176, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨177, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨178, [(228,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨179, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨180, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨181, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨182, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨183, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨184, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨185, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨186, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨187, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨188, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨189, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨190, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨191, [(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨192, [(256,258),(258,260),(260,262),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨193, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨194, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨195, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨196, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨197, [(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨198, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨199, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨200, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨203, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨204, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨205, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨206, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨207, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨208, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨209, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨210, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨211, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨212, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨213, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨214, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨215, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨216, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨227, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨230, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨232, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨233, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨235, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨236, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨237, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨238, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨239, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨240, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨241, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨242, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨243, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨244, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨245, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨246, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224),(224,226)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨251, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨255, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 76 312 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨1, [(188,190),(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨2, [(188,190),(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨3, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨5, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨6, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨7, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨8, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨9, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨10, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨11, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨12, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨13, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨14, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨15, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨17, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨18, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨19, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨20, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨21, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨24, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨26, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨27, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨28, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨29, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨30, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨31, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨32, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨33, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨34, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256)]⟩,
  ⟨35, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨36, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨37, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨38, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨39, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨40, [(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨41, [(202,204),(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨43, [(304,308),(308,312)]⟩,
  ⟨44, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨45, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨46, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨47, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨48, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨49, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨51, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨52, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨53, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨57, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨58, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨59, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨60, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨61, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨62, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨63, [(190,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨64, [(188,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨65, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨66, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨67, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨68, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨71, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨72, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨74, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨75, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨77, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨78, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨82, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨83, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨84, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨88, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨92, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨97, [(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨98, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨99, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨100, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨101, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨102, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨103, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨104, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨105, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨106, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨107, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨109, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨111, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨112, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨113, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨114, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨115, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨116, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨117, [(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨118, [(200,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨119, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨120, [(214,216),(216,218),(218,220)]⟩,
  ⟨147, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(208,210),(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨150, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨152, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,224),(224,232)]⟩,
  ⟨153, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨154, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨155, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨156, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(230,232),(232,236),(236,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨157, [(228,232),(232,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨158, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨159, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨160, [(222,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨161, [(222,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨162, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280)]⟩,
  ⟨163, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨164, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨166, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨167, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨168, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296)]⟩,
  ⟨169, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨170, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨171, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨172, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨173, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨174, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨175, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨176, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312)]⟩,
  ⟨177, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨178, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨179, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨180, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨181, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨182, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨183, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨184, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨185, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨186, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨187, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨188, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨189, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨190, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨191, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨192, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨193, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨194, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨195, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨196, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨197, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨198, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨199, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨200, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨204, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨205, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨206, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨207, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨208, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨209, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨210, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨211, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨212, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨213, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨214, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨215, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨216, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨227, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨230, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨231, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨233, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨235, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨236, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨237, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨238, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨239, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨240, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨241, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨249, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨252, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨253, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨254, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 76 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390)]⟩,
  ⟨1, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨2, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386),(386,388)]⟩,
  ⟨4, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨6, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨8, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374),(374,376)]⟩,
  ⟨9, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨10, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨11, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨17, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨18, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨19, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨20, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨23, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨24, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨27, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨28, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨29, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨30, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨31, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨32, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨33, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨34, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨35, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨36, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨37, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨38, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨39, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨40, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨41, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨45, [(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨46, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨47, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨48, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨49, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨50, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨51, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨52, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨53, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨54, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨55, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350)]⟩,
  ⟨56, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨57, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨58, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨59, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨60, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨61, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨62, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨63, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨64, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨65, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨66, [(190,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨67, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨68, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨70, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨71, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨72, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨74, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨75, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨76, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨77, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨78, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨79, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨81, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨82, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨83, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨84, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨85, [(184,186),(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨87, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨92, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨98, [(188,190)]⟩,
  ⟨99, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨100, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨101, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨102, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨103, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨104, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨105, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨106, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨107, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨109, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨110, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨111, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨112, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨113, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨114, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨115, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨116, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨117, [(186,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨118, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨119, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨120, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨121, [(198,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨122, [(200,202),(202,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨123, [(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨124, [(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨125, [(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨126, [(214,216),(216,224),(224,228),(228,230)]⟩,
  ⟨127, [(220,224),(224,226)]⟩,
  ⟨147, [(210,212),(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨150, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨151, [(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨152, [(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨154, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨155, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨157, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨158, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨159, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨160, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨161, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,212),(212,214),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨162, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨163, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨164, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨165, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨166, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨167, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨168, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨169, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨170, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨171, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨172, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨173, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨174, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨175, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨176, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302)]⟩,
  ⟨177, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨178, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨179, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨180, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨181, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨182, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨183, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨184, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨185, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨186, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨187, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨188, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨189, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨190, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨191, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨192, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨193, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨194, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨195, [(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨196, [(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨197, [(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨198, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨199, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨200, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨201, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨202, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨204, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨205, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨206, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨207, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨208, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨209, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨210, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨211, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨212, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨213, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨214, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨215, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨216, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨217, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨218, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨219, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨220, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨221, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨222, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨223, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨224, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨225, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨226, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨231, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨232, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨233, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨234, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨235, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨236, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨237, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨238, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨239, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨240, [(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨241, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨242, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨243, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨244, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨245, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨246, [(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨247, [(46,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨248, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨249, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨251, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨252, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨253, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨255, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 76 296 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,190),(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376)]⟩,
  ⟨6, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨7, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨8, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨9, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨10, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨11, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨12, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨13, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨16, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨17, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨18, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨19, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨20, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨22, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨24, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨26, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨27, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨28, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨29, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨30, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨31, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨32, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨33, [(180,182),(182,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨34, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨35, [(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨36, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨37, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨38, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨39, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨40, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨41, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨42, [(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨44, [(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨45, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨46, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨47, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨48, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨49, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨50, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨51, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨52, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨53, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨54, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨59, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨60, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨61, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨62, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨63, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨64, [(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨65, [(190,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨66, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨67, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨71, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨72, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨74, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨75, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨77, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨78, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨80, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨82, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨83, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨84, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨85, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨86, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨88, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨92, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨99, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨100, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨101, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨102, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨103, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨104, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨105, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨106, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨107, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨108, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨111, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨112, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨113, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨114, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨115, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨116, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨117, [(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨118, [(196,198),(198,200),(200,208),(208,224),(224,232)]⟩,
  ⟨119, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨120, [(206,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨121, [(216,218),(218,220)]⟩,
  ⟨147, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨150, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨151, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨154, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨155, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨156, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨157, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,212),(212,216),(216,218),(240,242),(242,244),(244,246),(246,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨158, [(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨159, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨160, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(232,234),(234,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨161, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨162, [(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨163, [(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨164, [(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨165, [(228,230),(230,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨166, [(228,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨167, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨168, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨169, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨170, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨171, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨172, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨173, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨174, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨175, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨176, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨177, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨178, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨179, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨180, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨181, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨182, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨183, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨184, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨185, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨186, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨187, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨188, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨189, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨190, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨191, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨192, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨193, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨194, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨195, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨196, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨197, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨198, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨199, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨200, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨201, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨202, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨204, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨205, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨206, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨207, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨208, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨209, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨210, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨211, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨212, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨213, [(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨214, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨215, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨216, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨217, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨219, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨220, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨221, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨222, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨223, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨224, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨225, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨226, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨231, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨232, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨234, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨235, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨236, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨237, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨238, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨239, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨240, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨241, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨242, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨243, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨244, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨245, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨246, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨247, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨248, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨249, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨251, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨253, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 76 312 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups10 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(190,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨2, [(188,190),(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨4, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376)]⟩,
  ⟨5, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨6, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨7, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨8, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨9, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨10, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨11, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨12, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨13, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨16, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨17, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨18, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨19, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨20, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨23, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨24, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨26, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨27, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨28, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨29, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨30, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨31, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨32, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨33, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨34, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨35, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨36, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨37, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨39, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨40, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨41, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨42, [(210,212),(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨44, [(280,282),(282,284),(284,286),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨45, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨46, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨47, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨48, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨49, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨51, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨52, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨57, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨58, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨59, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨60, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨61, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨62, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨63, [(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨64, [(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨65, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨66, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨67, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨68, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨69, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨71, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨72, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨74, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨75, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨77, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨78, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨80, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨82, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨83, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨84, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨89, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨90, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨92, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨99, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨100, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨101, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨102, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨103, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨104, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨105, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨106, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨107, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨108, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨109, [(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨110, [(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222)]⟩,
  ⟨111, [(190,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨112, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨113, [(194,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨114, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨115, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,224)]⟩,
  ⟨116, [(204,206),(206,208),(208,210),(210,212),(212,216),(216,218),(218,220)]⟩,
  ⟨147, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨148, [(208,210),(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨150, [(198,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨152, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨153, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨154, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨155, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,210),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨156, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(230,232),(232,236),(236,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266)]⟩,
  ⟨157, [(194,196),(196,198),(198,200),(228,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨158, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨159, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨160, [(222,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨161, [(222,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨162, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,286)]⟩,
  ⟨163, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨164, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨166, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨167, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨168, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨169, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨170, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨171, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨172, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨174, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨175, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨176, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312)]⟩,
  ⟨177, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨178, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨179, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨180, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨181, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨182, [(228,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨183, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨184, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨185, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨186, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨187, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨188, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨189, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨190, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨191, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨192, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨193, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨194, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨195, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨196, [(276,278),(278,280),(280,282),(282,284),(284,286),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨197, [(282,284),(284,286),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨198, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨199, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨200, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨201, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨202, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨204, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨205, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨206, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨207, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨208, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨209, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨210, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨211, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨212, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨213, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨214, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨215, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨216, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨217, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨219, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨220, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨221, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨225, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨226, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨227, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨229, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨231, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨232, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨234, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨235, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨236, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨237, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨238, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨239, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨240, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨241, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨242, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨243, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨244, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨245, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨246, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨248, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨251, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨255, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds10 : cellGroups10.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 76 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted10 : bandsSorted (flattenGroups cellGroups10) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount10 : 25992 ≤ countBands (flattenGroups cellGroups10) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((288:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : β ≤ ((272:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((272:ℝ)*(Real.pi/512)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 76| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 76 264 4 8 90112 94208 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : β ≤ ((264:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((264:ℝ)*(Real.pi/512)) := ⟨hL1.1,hcut3⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 260| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 76 260 4 4 94208 98304 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
        · have hR3 : β ∈ Icc ((264:ℝ)*(Real.pi/512)) ((272:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 268| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 76 268 4 4 94208 98304 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
    · have hR1 : β ∈ Icc ((272:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 76| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 76 280 4 8 90112 94208 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        have A : |α-angle 76| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 76 280 4 8 94208 98304 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : β ∈ Icc ((288:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((94208:ℝ)/65536)
    · have hL1 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : β ≤ ((304:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((288:ℝ)*(Real.pi/512)) ((304:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 76| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 296| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL1.1,hL1.2]
        exact witness_of_grouped_bands 76 296 4 8 90112 94208 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : β ≤ ((320:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((320:ℝ)*(Real.pi/512)) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 312| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL1.1,hL1.2]
          exact witness_of_grouped_bands 76 312 4 8 90112 94208 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
        · have hR3 : β ∈ Icc ((320:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 328| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL1.1,hL1.2]
          exact witness_of_grouped_bands 76 328 4 8 90112 94208 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
    · have hR1 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : β ≤ ((304:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((288:ℝ)*(Real.pi/512)) ((304:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 76| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 296| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 76 296 4 8 94208 98304 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
      · have hR2 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : β ≤ ((320:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((320:ℝ)*(Real.pi/512)) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 312| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
          exact witness_of_grouped_bands 76 312 4 8 94208 98304 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
        · have hR3 : β ∈ Icc ((320:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 328| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
          exact witness_of_grouped_bands 76 328 4 8 94208 98304 α β f A B F cellGroups10 cellBounds10 cellSorted10 cellCount10
