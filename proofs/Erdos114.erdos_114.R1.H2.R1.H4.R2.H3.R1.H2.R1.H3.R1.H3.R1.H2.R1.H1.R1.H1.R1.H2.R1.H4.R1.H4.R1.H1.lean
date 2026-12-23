import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
  ⟨0, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨1, [(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨2, [(204,206),(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨3, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨4, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨5, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨6, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨7, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨8, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨9, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨10, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨11, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨12, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨13, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨14, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨15, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨16, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨17, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨18, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨19, [(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨20, [(188,190),(190,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨21, [(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨23, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨24, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨25, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨26, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨27, [(184,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨28, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨29, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨30, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨31, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨32, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨33, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨34, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨35, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨36, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,258),(258,260)]⟩,
  ⟨37, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,258)]⟩,
  ⟨38, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨39, [(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨40, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨41, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨42, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨43, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨44, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨45, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,240)]⟩,
  ⟨46, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨49, [(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨50, [(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨51, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨52, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨53, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨54, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨55, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨56, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨57, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨58, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨59, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨60, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨61, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨62, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨65, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨66, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨69, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨70, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨72, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨73, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨74, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,338),(338,340)]⟩,
  ⟨75, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨76, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨77, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨78, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330),(330,332)]⟩,
  ⟨79, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨80, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨81, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨82, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨83, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨84, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨85, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨86, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨87, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨88, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨89, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨90, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨91, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨93, [(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨94, [(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨96, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238)]⟩,
  ⟨103, [(176,177),(177,178)]⟩,
  ⟨104, [(175,176),(176,177),(177,178),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨105, [(175,176),(176,177),(177,178),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨106, [(175,176),(176,177),(177,178),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨107, [(176,177),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222)]⟩,
  ⟨108, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨110, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨111, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨112, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨113, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨114, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨115, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨116, [(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨117, [(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨118, [(196,198),(198,200),(200,208),(208,224),(224,232)]⟩,
  ⟨119, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨120, [(202,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨121, [(204,206),(206,208),(208,216),(216,224),(224,232)]⟩,
  ⟨122, [(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨123, [(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨152, [(220,224),(224,228)]⟩,
  ⟨153, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨154, [(214,216),(216,224),(224,232)]⟩,
  ⟨155, [(214,216),(216,224),(224,232)]⟩,
  ⟨156, [(216,224),(224,232),(232,234)]⟩,
  ⟨157, [(216,224),(224,232),(232,234),(234,236),(236,238)]⟩,
  ⟨158, [(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨159, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨160, [(218,220),(220,224),(224,228),(228,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨161, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨162, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨163, [(220,224),(224,232),(232,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨164, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨165, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨166, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨167, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨168, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨169, [(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨170, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨171, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨172, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306)]⟩,
  ⟨173, [(206,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨174, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨175, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨176, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨177, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨178, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨179, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨180, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨181, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨182, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨183, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨184, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨185, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨186, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨187, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨188, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨189, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨190, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨191, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨192, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨193, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨194, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨195, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨196, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨197, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨198, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨199, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨200, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨201, [(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨202, [(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨204, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨205, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,240),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨206, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨207, [(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨208, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨209, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨210, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨211, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨212, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(312,314),(314,316),(316,318)]⟩,
  ⟨213, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨214, [(139,140),(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨215, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨216, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨217, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨218, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨219, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨220, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨221, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨222, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨223, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨224, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨225, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨226, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨227, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨228, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨229, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨230, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨231, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨232, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨233, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨234, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨235, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨236, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨237, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨238, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨239, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨240, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨242, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨243, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨244, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨245, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨246, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨248, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨249, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨250, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨251, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨252, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨253, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨255, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 24 376 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(210,211),(211,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨1, [(207,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨2, [(204,205),(205,206),(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨3, [(202,203),(203,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨4, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨5, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨6, [(199,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨7, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨8, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨9, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨10, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨11, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨12, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨13, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨14, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨15, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨16, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354)]⟩,
  ⟨17, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨18, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨19, [(188,189),(189,190),(190,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨20, [(187,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨21, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨22, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨23, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(306,307),(307,308),(308,309),(309,310)]⟩,
  ⟨24, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276)]⟩,
  ⟨25, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨26, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨27, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨28, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨29, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨30, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨31, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨32, [(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨33, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨34, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨35, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨36, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,261)]⟩,
  ⟨37, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨38, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,258),(258,259)]⟩,
  ⟨39, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨40, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨41, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨42, [(183,184),(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨43, [(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨44, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨45, [(197,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨46, [(203,204),(204,205),(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨47, [(213,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨49, [(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,301),(301,302),(302,303),(303,304),(304,305),(305,306),(306,307),(307,308),(308,309),(309,310),(310,311),(311,312),(312,313)]⟩,
  ⟨50, [(281,282),(282,283),(283,284),(284,285),(285,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨51, [(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨52, [(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨53, [(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨54, [(251,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨55, [(244,245),(245,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨56, [(239,240),(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨57, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨58, [(229,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨59, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨60, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨61, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨62, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨63, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨64, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨65, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨66, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨68, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨69, [(191,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨71, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨72, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨74, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨75, [(175,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨76, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨77, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨78, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨79, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨80, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨81, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨82, [(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨83, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨84, [(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨85, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,313)]⟩,
  ⟨86, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,309)]⟩,
  ⟨87, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,305),(305,306)]⟩,
  ⟨88, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,301),(301,302)]⟩,
  ⟨89, [(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,297)]⟩,
  ⟨90, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292),(292,293)]⟩,
  ⟨91, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨92, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨93, [(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,277),(277,278)]⟩,
  ⟨94, [(182,183),(183,184),(184,185),(185,186),(186,187),(195,196),(196,197),(197,198),(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨95, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨96, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨97, [(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,239)]⟩,
  ⟨104, [(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198)]⟩,
  ⟨105, [(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209)]⟩,
  ⟨106, [(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨107, [(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216),(216,217)]⟩,
  ⟨108, [(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219),(219,220)]⟩,
  ⟨109, [(186,187),(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,221)]⟩,
  ⟨110, [(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨111, [(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,223)]⟩,
  ⟨112, [(192,193),(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,223)]⟩,
  ⟨113, [(195,196),(196,197),(197,198),(198,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,223)]⟩,
  ⟨114, [(198,199),(199,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨115, [(203,204),(204,205),(205,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,219),(219,220)]⟩,
  ⟨116, [(204,205),(205,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,220),(220,221)]⟩,
  ⟨117, [(206,207),(207,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,220),(220,221)]⟩,
  ⟨118, [(210,211),(211,212),(212,213),(213,214),(214,216),(216,217),(217,218),(218,219)]⟩,
  ⟨152, [(218,219),(219,220),(220,224),(224,228)]⟩,
  ⟨153, [(213,214),(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨154, [(211,212),(212,213),(213,214),(214,216),(216,224),(224,232),(232,233)]⟩,
  ⟨155, [(211,212),(212,213),(213,214),(214,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨156, [(213,214),(214,216),(216,224),(224,232),(232,234),(234,235),(235,236),(236,237),(237,238)]⟩,
  ⟨157, [(214,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,243),(243,244),(244,245),(245,246),(246,247)]⟩,
  ⟨158, [(215,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,253),(253,254),(254,255)]⟩,
  ⟨159, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨160, [(216,224),(224,228),(228,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,267)]⟩,
  ⟨161, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨162, [(221,222),(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨163, [(219,220),(220,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨164, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨165, [(215,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨166, [(213,214),(214,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨167, [(211,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨168, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297)]⟩,
  ⟨169, [(208,210),(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨170, [(207,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,303)]⟩,
  ⟨171, [(207,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,305),(305,306)]⟩,
  ⟨172, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308),(308,309)]⟩,
  ⟨173, [(206,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,311),(311,312)]⟩,
  ⟨174, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨175, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨176, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨177, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨178, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨179, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨180, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨181, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨182, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨183, [(211,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨184, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨185, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨186, [(215,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨187, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨188, [(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨189, [(221,222),(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨190, [(223,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨191, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨192, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨193, [(231,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨194, [(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨195, [(237,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨196, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨197, [(247,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨198, [(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨199, [(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨200, [(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨201, [(270,271),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨202, [(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨203, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨204, [(200,201),(201,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237),(285,286),(286,287),(287,288),(288,289),(289,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨205, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,241),(241,242),(289,290),(290,291),(291,292),(292,293),(293,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨206, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245),(245,246),(293,294),(294,295),(295,296),(296,297),(297,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨207, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250),(296,297),(297,298),(298,299),(299,300),(300,301),(301,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨208, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(298,299),(299,300),(300,301),(301,302),(302,303),(303,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨209, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(301,302),(302,303),(303,304),(304,305),(305,306),(306,307),(307,308),(308,309),(309,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨210, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260),(303,304),(304,305),(305,306),(306,307),(307,308),(308,309),(309,310),(310,311),(311,312),(312,313),(316,318),(318,320)]⟩,
  ⟨211, [(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,263),(263,264),(306,307),(307,308),(308,309),(309,310),(310,311),(311,312),(312,313)]⟩,
  ⟨212, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267),(310,311),(311,312)]⟩,
  ⟨213, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨214, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨215, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨216, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨217, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨218, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨219, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨220, [(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨221, [(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨222, [(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288)]⟩,
  ⟨223, [(101,102),(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289),(289,290)]⟩,
  ⟨224, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨225, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨226, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨227, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨228, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨229, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨230, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨231, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨232, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨233, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨234, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨235, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨236, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,277),(277,278)]⟩,
  ⟨237, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨238, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,273),(273,274)]⟩,
  ⟨239, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨240, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨242, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨243, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨244, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨245, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨246, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨247, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨248, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨249, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨250, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨251, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,233)]⟩,
  ⟨252, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨253, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217)]⟩,
  ⟨255, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232),(232,233)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 24 376 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨2, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨3, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨4, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨5, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨13, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨16, [(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨17, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨18, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨19, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨20, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(184,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨25, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨26, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨27, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨28, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨29, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨30, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨31, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨32, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨33, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨34, [(172,176),(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨35, [(172,176),(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨36, [(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨37, [(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨38, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨39, [(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨40, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,256)]⟩,
  ⟨41, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨42, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨43, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨44, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨45, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨46, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨47, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨48, [(220,224),(224,228)]⟩,
  ⟨50, [(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨51, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨52, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨53, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨54, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨55, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨56, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨57, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨58, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨59, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨60, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨61, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨64, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨65, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨67, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨71, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨72, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨75, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨76, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨77, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨78, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨79, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨80, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨81, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨82, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨83, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨84, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨85, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨86, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨87, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨88, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨89, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨90, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨91, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨92, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨93, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨94, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨95, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨96, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨97, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨98, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨99, [(220,224),(224,228),(228,232)]⟩,
  ⟨104, [(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨105, [(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨106, [(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨107, [(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨108, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨109, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨111, [(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨112, [(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨113, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,228)]⟩,
  ⟨114, [(192,196),(196,200),(200,208),(208,224),(224,228)]⟩,
  ⟨115, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨116, [(196,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨117, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨118, [(208,212),(212,216),(216,224)]⟩,
  ⟨119, [(212,216),(216,220),(220,224)]⟩,
  ⟨152, [(220,224),(224,228)]⟩,
  ⟨153, [(216,224),(224,232)]⟩,
  ⟨154, [(212,216),(216,224),(224,232)]⟩,
  ⟨155, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨156, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨157, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨158, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨159, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨160, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨161, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨162, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨163, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨164, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨165, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨166, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨167, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨168, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨169, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨170, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨171, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨172, [(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨173, [(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨174, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨175, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨176, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨177, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨178, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨179, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨180, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨181, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨182, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨183, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨184, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨185, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨186, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨187, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨188, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨189, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨190, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨191, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨192, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨193, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨194, [(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨195, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨196, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨197, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨198, [(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨199, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨200, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨201, [(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨202, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨203, [(220,224),(224,228),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨204, [(204,208),(208,216),(216,224),(224,232),(232,236),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨205, [(196,200),(200,208),(208,224),(224,240),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨206, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨207, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨208, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨211, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨213, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨215, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨217, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨218, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨226, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨230, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨236, [(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨239, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨240, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨241, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨243, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨244, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨246, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨247, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨253, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨255, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 20 376 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨2, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨3, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨4, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨5, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨6, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨7, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨8, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨9, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨10, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376)]⟩,
  ⟨11, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨12, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨13, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨14, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨15, [(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨16, [(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨17, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨18, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨20, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨25, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨26, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨27, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨28, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨29, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨30, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨31, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨32, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨33, [(164,166),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨34, [(164,166),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨35, [(164,166),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨36, [(164,166),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨37, [(164,166),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨38, [(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨39, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨40, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨41, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨42, [(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨43, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨44, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨45, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨46, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨47, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨48, [(220,224),(224,228)]⟩,
  ⟨51, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨52, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨53, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨54, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨55, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨56, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨57, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨58, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨59, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨60, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨61, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨64, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨65, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨66, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨67, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨71, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨72, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨73, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨75, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨76, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨77, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨78, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨79, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨80, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨81, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨82, [(164,166),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨83, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨84, [(162,164),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨85, [(162,164),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨86, [(162,164),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨87, [(162,164),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨88, [(162,164),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨89, [(162,164),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨90, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨91, [(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨92, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨93, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨94, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨95, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨96, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨97, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨98, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨99, [(220,224),(224,228),(228,232)]⟩,
  ⟨105, [(196,200),(200,204),(204,208)]⟩,
  ⟨106, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨107, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨108, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨109, [(192,196),(196,200),(200,204),(204,208),(208,216),(216,220)]⟩,
  ⟨110, [(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨111, [(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨112, [(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨113, [(200,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨114, [(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨115, [(208,212),(212,216)]⟩,
  ⟨152, [(220,224),(224,228)]⟩,
  ⟨153, [(216,224),(224,232)]⟩,
  ⟨154, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨155, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨156, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨157, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨158, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨159, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨160, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨161, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨162, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276)]⟩,
  ⟨163, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨164, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨165, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨166, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨167, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨168, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨169, [(208,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨170, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨171, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨172, [(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨173, [(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨174, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨175, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨176, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨177, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨178, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨179, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨180, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨181, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨182, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨183, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨184, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨185, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨186, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨187, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨188, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨189, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨190, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨191, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨192, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨193, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨194, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨195, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨196, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨197, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨198, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨199, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨200, [(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨201, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨202, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨203, [(220,224),(224,228),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨204, [(204,208),(208,216),(216,224),(224,232),(232,236),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨205, [(196,200),(200,208),(208,224),(224,240),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨206, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨207, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨211, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨213, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨215, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨217, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨218, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨221, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨223, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨227, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨241, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨246, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨252, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨253, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨255, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 20 376 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨14, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨16, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨20, [(184,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨21, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨25, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨26, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨27, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨28, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨29, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨30, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨31, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨32, [(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨33, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨34, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨35, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨36, [(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨37, [(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨38, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨39, [(176,180),(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨40, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨41, [(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨42, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨43, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨44, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨45, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨46, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(216,220),(220,224),(224,232)]⟩,
  ⟨49, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨50, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨51, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨52, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨53, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨54, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨55, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨56, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨57, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨58, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨59, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨66, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨71, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨72, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨74, [(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨75, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨76, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨77, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨78, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨79, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨80, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨81, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨82, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨83, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨84, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨85, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨86, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨87, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨88, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨89, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨90, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨91, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨92, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨93, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨94, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨95, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨96, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨97, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨98, [(220,224),(224,232),(232,236)]⟩,
  ⟨104, [(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨105, [(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨106, [(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨107, [(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨108, [(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨109, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨110, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨111, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨112, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨113, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨114, [(196,200),(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨115, [(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨116, [(208,212),(212,216),(216,220)]⟩,
  ⟨152, [(216,224),(224,232)]⟩,
  ⟨153, [(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨155, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨156, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨157, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨158, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨159, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨160, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨161, [(216,224),(224,232),(232,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨162, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨163, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨164, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288)]⟩,
  ⟨166, [(212,216),(216,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨167, [(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨168, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨169, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨170, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨171, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨172, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨173, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨174, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨175, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨176, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨177, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨178, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨179, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨180, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨181, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨182, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨183, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨184, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨185, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨186, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨187, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨188, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨189, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨190, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨191, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨192, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨193, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨194, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨195, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨196, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨197, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨198, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨199, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨200, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨201, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨202, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨203, [(208,212),(212,216),(216,224),(224,232),(232,236),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨204, [(196,200),(200,208),(208,224),(224,240),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨205, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨206, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨207, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨210, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨212, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨217, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨218, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨226, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨227, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨228, [(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨232, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨235, [(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(54,56),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(54,56),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨248, [(52,54),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨249, [(52,54),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨250, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨251, [(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨252, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨253, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨254, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨255, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 28 376 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨2, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨3, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨5, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨15, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨17, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨19, [(184,192),(192,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨24, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨25, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨26, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨27, [(168,170),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨28, [(166,168),(168,170),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨29, [(166,168),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨30, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨31, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨32, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨33, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨34, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨35, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨36, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨37, [(166,168),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨38, [(172,176),(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨39, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨40, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨41, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨42, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨43, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨44, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨45, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨46, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(216,224),(224,232)]⟩,
  ⟨49, [(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨50, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨51, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨52, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨53, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨54, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨55, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨56, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨57, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨58, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨59, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨61, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨62, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(188,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨71, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨72, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨74, [(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨75, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨76, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨77, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨78, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨79, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨80, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨81, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨82, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨83, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨84, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨85, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨86, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨87, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨88, [(162,164),(164,166),(166,168),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨89, [(164,166),(166,168),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨90, [(166,168),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨91, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨92, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨93, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨94, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨95, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨96, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨97, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨98, [(220,224),(224,232),(232,236)]⟩,
  ⟨105, [(200,204)]⟩,
  ⟨106, [(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨107, [(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨108, [(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨109, [(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨110, [(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨111, [(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨112, [(204,208),(208,212),(212,216)]⟩,
  ⟨151, [(220,224),(224,228)]⟩,
  ⟨152, [(216,224),(224,232)]⟩,
  ⟨153, [(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨155, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨156, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨157, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨158, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨159, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨160, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨161, [(216,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨162, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨163, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨164, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨166, [(212,216),(216,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨167, [(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨168, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨169, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨170, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨171, [(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨172, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨173, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨174, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨175, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨176, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨177, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨178, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨179, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨180, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨181, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨182, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨183, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨184, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨185, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨186, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨187, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨188, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨189, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨190, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨191, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨192, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨193, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨194, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨195, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨196, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨197, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨198, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨199, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨200, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨201, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨202, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨203, [(208,212),(212,216),(216,224),(224,232),(232,236),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨204, [(196,200),(200,208),(208,224),(224,240),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨205, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨206, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨207, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨210, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨212, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨213, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨217, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨218, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨223, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨228, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨231, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨238, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨246, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨248, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨253, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨255, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 28 376 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨1, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨2, [(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨3, [(206,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨4, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨5, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨6, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨7, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨8, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨9, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨10, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨11, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨12, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨13, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨14, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨15, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨16, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨17, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨18, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨19, [(190,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨20, [(187,188),(188,190),(190,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,270),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨21, [(186,187),(187,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨22, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨23, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨24, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨25, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨26, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨27, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨28, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨29, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨30, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨31, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨32, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨33, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨34, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨35, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨36, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨37, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨38, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨39, [(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨40, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨41, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨42, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨43, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨44, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨45, [(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨46, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨48, [(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨49, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨50, [(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨51, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨52, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨53, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨54, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨55, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨56, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨57, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨58, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨59, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨60, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨61, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨63, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨64, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨65, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨66, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨67, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨69, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨70, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨71, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨72, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨73, [(176,192),(192,256),(256,320),(320,336),(336,340),(340,342)]⟩,
  ⟨74, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨75, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨76, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨77, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨78, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨79, [(164,165),(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨80, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨81, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨82, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨83, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨84, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨85, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨86, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨87, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨88, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨89, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨90, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨91, [(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨93, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨94, [(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨96, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238)]⟩,
  ⟨103, [(186,187),(187,188)]⟩,
  ⟨104, [(182,183),(183,184),(184,185),(185,186),(186,187),(187,188)]⟩,
  ⟨105, [(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨106, [(181,182),(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨107, [(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨108, [(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨109, [(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨110, [(187,188),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨111, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,224)]⟩,
  ⟨112, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨113, [(198,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨114, [(204,206),(206,208),(208,210),(210,212),(212,216),(216,218),(218,220)]⟩,
  ⟨152, [(220,224),(224,228)]⟩,
  ⟨153, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨154, [(216,224),(224,232),(232,234)]⟩,
  ⟨155, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨156, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨157, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨158, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258)]⟩,
  ⟨159, [(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨160, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨161, [(218,220),(220,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨162, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨163, [(214,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨164, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨165, [(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨166, [(204,206),(206,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨167, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨168, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨169, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨170, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨171, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨172, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨173, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨174, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨175, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨176, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨177, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨178, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨179, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨180, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨181, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨182, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨183, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨184, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨185, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨186, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨187, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨188, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨189, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨190, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨191, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨192, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨193, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨194, [(228,230),(230,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨195, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨196, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨197, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨198, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨199, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨200, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨201, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨202, [(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨204, [(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨205, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,240),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨206, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨207, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨208, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨209, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨210, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨211, [(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨212, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨213, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨214, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨215, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨216, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨217, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨218, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨219, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨220, [(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨221, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨222, [(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨223, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨224, [(99,100),(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨225, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨226, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨227, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨228, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨229, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨230, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨231, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨232, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨233, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨234, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨235, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨236, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨237, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨238, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨239, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨240, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨241, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨243, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨244, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨247, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨248, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨249, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨250, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨251, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨252, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨253, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨254, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨255, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 24 392 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨1, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨2, [(207,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨3, [(205,206),(206,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨4, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨5, [(203,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨6, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨7, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨8, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨9, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨10, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨11, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨12, [(199,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨13, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨14, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨15, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨16, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨17, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨18, [(189,190),(190,192),(192,208),(208,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨19, [(187,188),(188,190),(190,192),(192,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨20, [(186,187),(187,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨21, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270),(270,271),(271,272)]⟩,
  ⟨22, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨23, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨24, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨25, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨26, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨27, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨28, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨29, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨30, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨31, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨32, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨33, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨34, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨35, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨36, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨37, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨38, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,258),(258,259)]⟩,
  ⟨39, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨40, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨41, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨42, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨43, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨44, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨45, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨46, [(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨47, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨48, [(293,294),(294,295),(306,308),(308,310),(310,312)]⟩,
  ⟨49, [(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨50, [(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨51, [(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨52, [(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨53, [(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨54, [(246,247),(247,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨55, [(240,241),(241,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨56, [(234,235),(235,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨57, [(230,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨58, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨59, [(221,222),(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨60, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨61, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨62, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨63, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨64, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨66, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨67, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨68, [(191,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨69, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨70, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨71, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨72, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨73, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨74, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨75, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨76, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨77, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨78, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨79, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨80, [(164,165),(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨81, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨82, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨83, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨84, [(160,161),(161,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨85, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨86, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨87, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨88, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨89, [(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨90, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292),(292,293)]⟩,
  ⟨91, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨92, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨93, [(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,277)]⟩,
  ⟨94, [(196,197),(197,198),(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨95, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨96, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,239)]⟩,
  ⟨106, [(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205)]⟩,
  ⟨107, [(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210)]⟩,
  ⟨108, [(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,206),(206,207),(207,208),(208,209),(209,210),(210,211),(211,212)]⟩,
  ⟨109, [(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210),(210,211),(211,212)]⟩,
  ⟨110, [(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210),(210,211),(211,212)]⟩,
  ⟨152, [(220,224),(224,228)]⟩,
  ⟨153, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨154, [(215,216),(216,224),(224,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨155, [(215,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,243),(243,244),(244,245)]⟩,
  ⟨156, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,249),(249,250),(250,251)]⟩,
  ⟨157, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256)]⟩,
  ⟨158, [(214,215),(215,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨159, [(215,216),(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨160, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,271)]⟩,
  ⟨161, [(217,218),(218,220),(220,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨162, [(215,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨163, [(213,214),(214,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨164, [(210,211),(211,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨165, [(207,208),(208,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨166, [(204,205),(205,206),(206,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨167, [(203,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨168, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨169, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨170, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨171, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨172, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨173, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨174, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨175, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨176, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨177, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨178, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨179, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨180, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨181, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨182, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨183, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨184, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨185, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨186, [(211,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨187, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨188, [(215,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨189, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨190, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨191, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨192, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨193, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨194, [(231,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨195, [(235,236),(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨196, [(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨197, [(244,245),(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨198, [(250,251),(251,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨199, [(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨200, [(263,264),(264,265),(265,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨201, [(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨202, [(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨203, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(279,280),(280,281),(281,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨204, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨205, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,241),(241,242),(287,288),(288,289),(289,290),(290,291),(291,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨206, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245),(245,246),(291,292),(292,293),(293,294),(294,295),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨207, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250),(294,295),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨208, [(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨209, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨210, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260),(260,261),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨211, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨212, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267)]⟩,
  ⟨213, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨214, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨215, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨216, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨217, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨218, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨219, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨220, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨221, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨222, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨223, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286),(286,287),(287,288)]⟩,
  ⟨224, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨225, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨226, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨227, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨228, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨229, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨230, [(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨231, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨232, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨233, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨234, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨235, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨236, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨237, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,273),(273,274)]⟩,
  ⟨238, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨239, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨240, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨241, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨242, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨243, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259),(259,260)]⟩,
  ⟨244, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨245, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨247, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨248, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨249, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,241),(241,242)]⟩,
  ⟨250, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨251, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,233)]⟩,
  ⟨252, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨253, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,217)]⟩,
  ⟨254, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217)]⟩,
  ⟨255, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 24 392 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨1, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨2, [(207,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨3, [(205,206),(206,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨4, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨5, [(203,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨6, [(203,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨7, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨8, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨9, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨10, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨11, [(199,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨12, [(198,199),(199,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨13, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨14, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨15, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨16, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨17, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨18, [(188,190),(190,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨19, [(186,187),(187,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨20, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨21, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(301,302),(302,303),(303,304),(304,305),(305,306),(306,307),(307,308),(308,309),(309,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨22, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270),(270,271),(271,272)]⟩,
  ⟨23, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨24, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨25, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨26, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨27, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨28, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨29, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨30, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨31, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨32, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨33, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨34, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨35, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨36, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨37, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,260),(260,261)]⟩,
  ⟨38, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,258),(258,259),(259,260)]⟩,
  ⟨39, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,257),(257,258)]⟩,
  ⟨40, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨41, [(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨42, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨43, [(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨44, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨45, [(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨46, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨47, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨48, [(299,300),(300,301),(301,302),(302,303),(303,304),(304,305),(305,306),(306,307),(307,308),(308,309),(309,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨49, [(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨50, [(277,278),(278,279),(279,280),(280,281),(281,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨51, [(270,271),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨52, [(262,263),(263,264),(264,265),(265,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨53, [(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨54, [(248,249),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨55, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨56, [(237,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨57, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨58, [(227,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨59, [(223,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350)]⟩,
  ⟨60, [(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨61, [(215,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨62, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨64, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨65, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨66, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨68, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨69, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨70, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨71, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨72, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨74, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨75, [(175,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨76, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨77, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨78, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨79, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨80, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨81, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨82, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨83, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨84, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨85, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨86, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,311)]⟩,
  ⟨87, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306),(306,307)]⟩,
  ⟨88, [(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,303)]⟩,
  ⟨89, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨90, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,293),(293,294)]⟩,
  ⟨91, [(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨92, [(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,283),(283,284)]⟩,
  ⟨93, [(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(199,200),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨95, [(205,206),(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨96, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,239)]⟩,
  ⟨152, [(220,224),(224,228),(228,229)]⟩,
  ⟨153, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨154, [(215,216),(216,224),(224,232),(232,234),(234,236),(236,237),(237,238),(238,239)]⟩,
  ⟨155, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,243),(243,244),(244,245),(245,246)]⟩,
  ⟨156, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,251),(251,252)]⟩,
  ⟨157, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨158, [(214,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨159, [(215,216),(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨160, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨161, [(217,218),(218,220),(220,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277)]⟩,
  ⟨162, [(215,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨163, [(213,214),(214,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨164, [(211,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨165, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨166, [(205,206),(206,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295),(295,296)]⟩,
  ⟨167, [(204,206),(206,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,299)]⟩,
  ⟨168, [(203,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨169, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,305)]⟩,
  ⟨170, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨171, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,311)]⟩,
  ⟨172, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,313),(313,314)]⟩,
  ⟨173, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨174, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨175, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨176, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨177, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨178, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨179, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨180, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨181, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨182, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨183, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨184, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨185, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨186, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨187, [(215,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨188, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨189, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨190, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨191, [(224,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨192, [(227,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨193, [(230,231),(231,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨194, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨195, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨196, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨197, [(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨198, [(253,254),(254,255),(255,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨199, [(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨200, [(266,267),(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨201, [(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨202, [(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨203, [(213,214),(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(281,282),(282,283),(283,284),(284,285),(285,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨204, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(286,287),(287,288),(288,289),(289,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨205, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(291,292),(292,293),(293,294),(294,295),(295,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨206, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨207, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(298,299),(299,300),(300,301),(301,302),(302,303),(303,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨208, [(168,169),(169,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254),(301,302),(302,303),(303,304),(304,305),(305,306),(306,307),(307,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨209, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(304,305),(305,306),(306,307),(307,308),(308,309),(309,310),(310,311),(311,312),(312,313),(313,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨210, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260),(308,309),(309,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨211, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263),(313,314)]⟩,
  ⟨212, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨213, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨214, [(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨215, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨216, [(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275)]⟩,
  ⟨217, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨218, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨219, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨220, [(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨221, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282),(282,283)]⟩,
  ⟨222, [(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨223, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨224, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨225, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨226, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨227, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨228, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨229, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨230, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨231, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨232, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨233, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨234, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,277),(277,278)]⟩,
  ⟨235, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨236, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨237, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨238, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨239, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨240, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨242, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨243, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨244, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨245, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨247, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨248, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨249, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨250, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨251, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,233)]⟩,
  ⟨252, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨253, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217)]⟩,
  ⟨254, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216),(216,217)]⟩,
  ⟨255, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,228),(228,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 24 392 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨1, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨2, [(207,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨3, [(205,206),(206,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨4, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨5, [(203,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨6, [(128,129),(129,130),(203,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨7, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(202,203),(203,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨8, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨9, [(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨10, [(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨11, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(199,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨12, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨13, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨14, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨15, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨16, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354)]⟩,
  ⟨17, [(188,189),(189,190),(190,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨18, [(187,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨19, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨20, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨21, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(301,302),(302,303)]⟩,
  ⟨22, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨23, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨24, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨25, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨26, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨27, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨28, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨29, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨30, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨31, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨32, [(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨33, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨34, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨35, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨36, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨37, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨38, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,258),(258,260),(260,261)]⟩,
  ⟨39, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,258),(258,259)]⟩,
  ⟨40, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨41, [(176,177),(177,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨42, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨43, [(184,185),(185,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨44, [(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨45, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,241),(241,242)]⟩,
  ⟨46, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨47, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨49, [(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨50, [(281,282),(282,283),(283,284),(284,285),(285,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨51, [(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨52, [(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨53, [(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨54, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨55, [(245,246),(246,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨56, [(239,240),(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨57, [(234,235),(235,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨58, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨59, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350)]⟩,
  ⟨60, [(221,222),(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨61, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨62, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨63, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨64, [(207,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨65, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨67, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨68, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨70, [(189,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨71, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨72, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨73, [(181,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨74, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨75, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨76, [(174,175),(175,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨77, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨78, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨79, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨80, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨81, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨82, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨83, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨84, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨85, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨86, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨87, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨88, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,303)]⟩,
  ⟨89, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,299)]⟩,
  ⟨90, [(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295)]⟩,
  ⟨91, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,289),(289,290)]⟩,
  ⟨92, [(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨93, [(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨94, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨95, [(206,207),(207,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨97, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249),(249,250),(250,251)]⟩,
  ⟨98, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,239)]⟩,
  ⟨152, [(219,220),(220,224),(224,228),(228,229)]⟩,
  ⟨153, [(216,218),(218,220),(220,224),(224,228),(228,232),(232,233),(233,234),(234,235)]⟩,
  ⟨154, [(214,215),(215,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,239),(239,240)]⟩,
  ⟨155, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,245),(245,246),(246,247)]⟩,
  ⟨156, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,251),(251,252),(252,253)]⟩,
  ⟨157, [(213,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259)]⟩,
  ⟨158, [(214,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨159, [(214,216),(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨160, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨161, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨162, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,281),(281,282)]⟩,
  ⟨163, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,285),(285,286)]⟩,
  ⟨164, [(211,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,289),(289,290)]⟩,
  ⟨165, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,293),(293,294)]⟩,
  ⟨166, [(206,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297)]⟩,
  ⟨167, [(205,206),(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨168, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨169, [(203,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨170, [(203,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨171, [(202,203),(203,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨172, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨173, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨174, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨175, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨176, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨177, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨178, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨179, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨180, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨181, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨182, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨183, [(211,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨184, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨185, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨186, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨187, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨188, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨189, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨190, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨191, [(227,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨192, [(230,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨193, [(233,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨194, [(237,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨195, [(241,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨196, [(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨197, [(250,251),(251,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨198, [(256,257),(257,258),(258,259),(259,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨199, [(263,264),(264,265),(265,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨200, [(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨201, [(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨202, [(279,280),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨203, [(213,214),(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨204, [(199,200),(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(290,291),(291,292),(292,293),(293,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨205, [(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨206, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247),(298,299),(299,300),(300,301),(301,302),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨207, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨208, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254),(318,320),(320,322),(322,324)]⟩,
  ⟨209, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨210, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨211, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨212, [(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨213, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨214, [(136,137),(137,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨215, [(131,132),(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨216, [(127,128),(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨217, [(123,124),(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨218, [(119,120),(120,121),(121,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨219, [(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨220, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨221, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨222, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨223, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨224, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨225, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨226, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨227, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨228, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨229, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨230, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨231, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨232, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨233, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,277),(277,278)]⟩,
  ⟨234, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨235, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨236, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨237, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨238, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨239, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨240, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨241, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨242, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨243, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨244, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨245, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨246, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨247, [(51,52),(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨248, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨249, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨250, [(51,52),(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨251, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨252, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨253, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217)]⟩,
  ⟨254, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216),(216,217)]⟩,
  ⟨255, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,228),(228,230),(230,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 24 392 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((384:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((368:ℝ)*(Real.pi/512)) ((384:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 376| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 24 376 8 8 81920 86016 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 376| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 24 376 8 8 86016 90112 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : α ≤ ((24:ℝ)*(Real.pi/512))
      · have hL2 : α ∈ Icc ((16:ℝ)*(Real.pi/512)) ((24:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut2⟩
        by_cases hcut3 : f ≤ ((94208:ℝ)/65536)
        · have hL3 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut3⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL2.1,hL2.2]
          have B : |β-angle 376| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 20 376 4 8 90112 94208 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
        · have hR3 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL2.1,hL2.2]
          have B : |β-angle 376| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 20 376 4 8 94208 98304 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : α ∈ Icc ((24:ℝ)*(Real.pi/512)) ((32:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,ha.2⟩
        by_cases hcut3 : f ≤ ((94208:ℝ)/65536)
        · have hL3 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut3⟩
          have A : |α-angle 28| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have B : |β-angle 376| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 28 376 4 8 90112 94208 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have A : |α-angle 28| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have B : |β-angle 376| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 28 376 4 8 94208 98304 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
  · have hR0 : β ∈ Icc ((384:ℝ)*(Real.pi/512)) ((400:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 392| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 24 392 8 8 81920 86016 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 392| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 24 392 8 8 86016 90112 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 392| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 24 392 8 8 90112 94208 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 392| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 24 392 8 8 94208 98304 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
