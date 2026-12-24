import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
  ⟨0, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨1, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨2, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨3, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨4, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨5, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨6, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨7, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨8, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨9, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨10, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨11, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨12, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨13, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277)]⟩,
  ⟨14, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨15, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨16, [(187,188),(188,190),(190,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨17, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨18, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,263)]⟩,
  ⟨19, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨20, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨21, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨22, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨23, [(124,125),(125,126),(126,127),(127,128),(128,129),(203,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250)]⟩,
  ⟨24, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(205,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨25, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(208,224),(224,232),(232,240),(240,242),(242,243),(243,244)]⟩,
  ⟨26, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(211,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨27, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(214,215),(215,216),(216,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨28, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,155),(155,156),(156,157),(157,158),(158,159),(220,224),(224,228),(228,229),(229,230)]⟩,
  ⟨29, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164)]⟩,
  ⟨30, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(166,167)]⟩,
  ⟨31, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(168,169),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨32, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨33, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(268,269),(269,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨34, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(261,262),(262,263),(263,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨35, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(255,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨36, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(168,169),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨37, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(244,245),(245,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨38, [(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(166,167),(239,240),(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨39, [(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(235,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350)]⟩,
  ⟨40, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(230,231),(231,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨41, [(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨42, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨43, [(219,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨44, [(215,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨46, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨47, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨49, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨50, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨51, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨52, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨54, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨55, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨56, [(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨57, [(190,191),(191,192),(192,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨58, [(190,192),(192,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨59, [(189,190),(190,192),(192,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨60, [(189,190),(190,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨61, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨62, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨63, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨64, [(189,190),(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨65, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨66, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨67, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨68, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨69, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨70, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨71, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨72, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨73, [(199,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨74, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨75, [(203,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨76, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨77, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨79, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237)]⟩,
  ⟨85, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186)]⟩,
  ⟨86, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,195),(195,196),(196,197),(197,198)]⟩,
  ⟨87, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨88, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨89, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨90, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨91, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨93, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨94, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨96, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨97, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨98, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨100, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨101, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨102, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨104, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(155,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨106, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨107, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,257)]⟩,
  ⟨108, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨109, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,258),(258,259)]⟩,
  ⟨110, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,260),(260,261)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨113, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨115, [(172,174),(174,176),(176,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨116, [(175,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨117, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨118, [(179,180),(180,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨120, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨121, [(187,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨123, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨125, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨126, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨127, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,263),(263,264),(264,265)]⟩,
  ⟨128, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,263),(263,264),(264,265)]⟩,
  ⟨129, [(215,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264),(264,265)]⟩,
  ⟨130, [(229,230),(230,231),(231,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264),(264,265)]⟩,
  ⟨131, [(234,235),(235,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264)]⟩,
  ⟨132, [(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264),(264,265)]⟩,
  ⟨133, [(216,218),(218,220),(220,224),(224,228),(229,230),(230,231),(231,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264)]⟩,
  ⟨134, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264)]⟩,
  ⟨135, [(205,206),(206,208),(208,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨136, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256),(256,257),(257,258)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254),(254,255)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨140, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨141, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨142, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨143, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨144, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨145, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨146, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219),(219,220)]⟩,
  ⟨184, [(211,212),(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨185, [(201,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨186, [(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240)]⟩,
  ⟨187, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨188, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨190, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨191, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨192, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨193, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨194, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨196, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,259),(259,260)]⟩,
  ⟨197, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,261)]⟩,
  ⟨198, [(126,127),(127,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨199, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨200, [(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨201, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨202, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨203, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨204, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨205, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨206, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨207, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨208, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨209, [(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨210, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨211, [(78,79),(79,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨212, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨213, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨214, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,277),(277,278)]⟩,
  ⟨215, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨216, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,275)]⟩,
  ⟨217, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,273),(273,274)]⟩,
  ⟨218, [(64,65),(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨219, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨221, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨222, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨223, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨224, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨225, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨226, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨227, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨228, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨229, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨231, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨232, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,217),(217,218)]⟩,
  ⟨233, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,207)]⟩,
  ⟨234, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,199),(199,200),(200,201)]⟩,
  ⟨235, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(221,222),(222,224),(224,228),(228,230),(230,231)]⟩,
  ⟨236, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194),(194,195),(195,196),(196,197),(215,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨237, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,195),(195,196),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨238, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨239, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨240, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨241, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨242, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨243, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨244, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨245, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨246, [(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨247, [(76,77),(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨248, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨249, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨250, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨251, [(87,88),(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨252, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨253, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨254, [(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨255, [(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 216 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨1, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨2, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨3, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨4, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨5, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨6, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨7, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,299)]⟩,
  ⟨8, [(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨9, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨10, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨11, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨12, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨13, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨14, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨15, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨16, [(186,187),(187,188),(188,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨17, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨18, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨19, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨20, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨21, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨22, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨23, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨24, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(205,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨25, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(207,208),(208,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨26, [(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(210,211),(211,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨27, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(214,216),(216,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨28, [(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,155),(155,156),(156,157),(157,158),(220,224),(224,228),(228,229),(229,230)]⟩,
  ⟨29, [(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164)]⟩,
  ⟨30, [(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(166,167),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨31, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨32, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨33, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨34, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171),(262,263),(263,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨35, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(255,256),(256,257),(257,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨36, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(250,251),(251,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨37, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(245,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨38, [(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(240,241),(241,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨39, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(235,236),(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨40, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(231,232),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨41, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(166,167),(227,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨42, [(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164),(164,165),(223,224),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨43, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨44, [(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨45, [(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(213,214),(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨47, [(207,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨48, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨49, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨50, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨52, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨53, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨54, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨55, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨56, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨57, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨58, [(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨59, [(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨60, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨61, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨62, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨63, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨64, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨65, [(190,191),(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨66, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨67, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨68, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨69, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨70, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,299)]⟩,
  ⟨71, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295)]⟩,
  ⟨72, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨73, [(198,199),(199,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨74, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨75, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨76, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨77, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨79, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨86, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189)]⟩,
  ⟨87, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,195),(195,196),(196,197),(197,198),(198,199)]⟩,
  ⟨88, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨89, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,211)]⟩,
  ⟨90, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,215),(215,216)]⟩,
  ⟨91, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨92, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨93, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨94, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨95, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨96, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨97, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨98, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨100, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨101, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨102, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨103, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨104, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨105, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨106, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨107, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨108, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨109, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨110, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,257)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,257),(257,258)]⟩,
  ⟨112, [(168,172),(172,176),(176,192),(192,256),(256,258),(258,259)]⟩,
  ⟨113, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,258),(258,260)]⟩,
  ⟨114, [(171,172),(172,176),(176,192),(192,256),(256,260),(260,261)]⟩,
  ⟨115, [(174,176),(176,184),(184,192),(192,256),(256,260),(260,261)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨118, [(180,182),(182,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨119, [(183,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨120, [(185,186),(186,188),(188,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨121, [(188,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨122, [(190,191),(191,192),(192,208),(208,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨123, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨124, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,263)]⟩,
  ⟨126, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨127, [(207,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨128, [(211,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262)]⟩,
  ⟨129, [(215,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262)]⟩,
  ⟨130, [(231,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262)]⟩,
  ⟨131, [(234,235),(235,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262)]⟩,
  ⟨132, [(232,233),(233,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262),(262,263)]⟩,
  ⟨133, [(216,218),(218,220),(220,224),(224,228),(229,230),(230,231),(231,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨134, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262)]⟩,
  ⟨135, [(204,205),(205,206),(206,208),(208,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨136, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250),(250,251)]⟩,
  ⟨139, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨140, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨141, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,241),(241,242)]⟩,
  ⟨142, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨143, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨144, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨145, [(193,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨146, [(198,199),(199,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,215),(215,216)]⟩,
  ⟨184, [(211,212),(212,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨185, [(200,201),(201,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨186, [(192,193),(193,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨187, [(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨188, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨190, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨191, [(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨192, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨193, [(150,151),(151,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨194, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨196, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,259)]⟩,
  ⟨197, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,258),(258,260),(260,261)]⟩,
  ⟨198, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨199, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨200, [(115,116),(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨201, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨202, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨203, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨204, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨205, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨206, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨207, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,277),(277,278)]⟩,
  ⟨208, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨209, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨210, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨211, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨212, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨213, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,277),(277,278)]⟩,
  ⟨214, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨215, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨216, [(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨217, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨218, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨219, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨220, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨221, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨222, [(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨223, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨224, [(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨225, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨227, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨228, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨229, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨230, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨232, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,217)]⟩,
  ⟨233, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨234, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,199),(199,200)]⟩,
  ⟨235, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,195),(195,196),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨236, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194),(194,195),(215,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨237, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨238, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,191),(191,192),(192,193),(193,194),(201,202),(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨239, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨240, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨241, [(62,63),(63,64),(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨242, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨243, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨244, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨245, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨246, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨247, [(74,75),(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨248, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨249, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨250, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286),(286,287)]⟩,
  ⟨251, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨252, [(89,90),(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨253, [(93,94),(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨254, [(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨255, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291),(291,292),(292,293)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 216 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨1, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨2, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨3, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨4, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨5, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨6, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨7, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,299),(299,300),(300,301)]⟩,
  ⟨8, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨9, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨10, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨11, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨12, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨13, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨14, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨15, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨16, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨17, [(187,188),(188,190),(190,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨18, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨19, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,261),(261,262)]⟩,
  ⟨20, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨21, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨22, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨23, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251)]⟩,
  ⟨24, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨25, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(207,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨26, [(109,110),(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨27, [(108,109),(109,110),(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(214,216),(216,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨28, [(107,108),(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(219,220),(220,224),(224,228),(228,229),(229,230)]⟩,
  ⟨29, [(107,108),(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(162,163)]⟩,
  ⟨30, [(107,108),(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨31, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨32, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨33, [(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171),(269,270),(270,271),(271,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨34, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(262,263),(263,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨35, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(256,257),(257,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨36, [(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(250,251),(251,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨37, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(245,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨38, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(241,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨39, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨40, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨41, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨42, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨43, [(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨44, [(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(217,218),(218,220),(220,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨45, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨46, [(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(210,211),(211,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨47, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨48, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨49, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨50, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨51, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358)]⟩,
  ⟨52, [(198,199),(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨54, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨55, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨56, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨57, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨58, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨60, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨61, [(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨62, [(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨64, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨65, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨66, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨67, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨68, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨69, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨70, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300),(300,301)]⟩,
  ⟨71, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295),(295,296)]⟩,
  ⟨72, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨73, [(198,199),(199,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨74, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨75, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨76, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨77, [(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259)]⟩,
  ⟨78, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨79, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨87, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189)]⟩,
  ⟨88, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,195),(195,196),(196,197),(197,198),(198,199)]⟩,
  ⟨89, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,203),(203,204),(204,205)]⟩,
  ⟨90, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,209),(209,210)]⟩,
  ⟨91, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨92, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,217),(217,218)]⟩,
  ⟨93, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,221)]⟩,
  ⟨94, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨95, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨96, [(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨97, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨98, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨99, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨100, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨101, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨102, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨103, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨104, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨105, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨107, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨108, [(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨109, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨111, [(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨112, [(169,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨113, [(171,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨114, [(173,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,257)]⟩,
  ⟨115, [(175,176),(176,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨116, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,258),(258,259)]⟩,
  ⟨117, [(179,180),(180,184),(184,192),(192,224),(224,256),(256,258),(258,259),(259,260)]⟩,
  ⟨118, [(181,182),(182,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨119, [(184,188),(188,192),(192,224),(224,256),(256,258),(258,260),(260,261)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,256),(256,258),(258,260),(260,261)]⟩,
  ⟨121, [(189,190),(190,192),(192,208),(208,224),(224,240),(240,256),(256,258),(258,260),(260,261)]⟩,
  ⟨122, [(191,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨124, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨125, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨126, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨127, [(207,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260)]⟩,
  ⟨128, [(211,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨129, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨130, [(231,232),(232,233),(233,234),(234,235),(235,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,255),(255,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨131, [(235,236),(236,237),(237,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨132, [(232,233),(233,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260),(260,261)]⟩,
  ⟨133, [(216,218),(218,220),(220,224),(224,228),(229,230),(230,231),(231,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨134, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260),(260,261)]⟩,
  ⟨135, [(204,205),(205,206),(206,208),(208,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256),(256,257),(257,258)]⟩,
  ⟨136, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,253),(253,254),(254,255)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,251),(251,252)]⟩,
  ⟨138, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨139, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨140, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨141, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨142, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨143, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,233)]⟩,
  ⟨144, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨145, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨146, [(201,202),(202,203),(203,204),(204,205),(205,206),(206,208),(208,209),(209,210),(210,211),(211,212)]⟩,
  ⟨184, [(210,211),(211,212),(212,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨185, [(200,201),(201,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨186, [(192,193),(193,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨187, [(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨189, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨190, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨191, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨192, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨193, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨194, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨195, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,257),(257,258)]⟩,
  ⟨196, [(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,259)]⟩,
  ⟨197, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨198, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,261),(261,262)]⟩,
  ⟨199, [(118,119),(119,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨200, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨201, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨202, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨203, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨204, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨205, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨206, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨207, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨208, [(82,83),(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨209, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨210, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨211, [(74,75),(75,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨212, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨213, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨214, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨215, [(65,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨216, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,273)]⟩,
  ⟨217, [(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨218, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨220, [(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨221, [(56,57),(57,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨222, [(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,261)]⟩,
  ⟨223, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨224, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨225, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨226, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨228, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨229, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨230, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨231, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨232, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,215)]⟩,
  ⟨233, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨234, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(198,199)]⟩,
  ⟨235, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,193),(193,194),(194,195),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨236, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,191),(191,192),(192,193),(215,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨237, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,189),(189,190),(190,191),(191,192),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨238, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,189),(189,190),(190,191),(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨239, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨240, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨241, [(60,61),(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨242, [(62,63),(63,64),(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨243, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨244, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨245, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨246, [(70,71),(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨247, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨248, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨249, [(78,79),(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨250, [(81,82),(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨251, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨252, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨253, [(92,93),(93,94),(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨254, [(96,97),(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨255, [(98,99),(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 216 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨1, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨2, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨3, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨4, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨5, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨6, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨7, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨8, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨9, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨11, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨15, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨16, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨18, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨19, [(190,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨20, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨21, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨22, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨23, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨24, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨25, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(130,132),(132,134),(134,136),(208,224),(224,240)]⟩,
  ⟨27, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨28, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(216,224),(224,232)]⟩,
  ⟨29, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156)]⟩,
  ⟨30, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨32, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨33, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨34, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨35, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨36, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨37, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨38, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨39, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨40, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨42, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨61, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨64, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨65, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨66, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨69, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨70, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨71, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨72, [(192,194),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨73, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨74, [(200,208),(208,224),(224,240),(240,256),(256,272),(272,276),(276,280)]⟩,
  ⟨75, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨76, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨77, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨78, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨79, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨80, [(220,224),(224,228)]⟩,
  ⟨83, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨84, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨85, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨86, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨87, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨88, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨90, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨91, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨108, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(168,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(172,174),(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨120, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,264)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨123, [(190,192),(192,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨128, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨129, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨130, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨131, [(236,240),(240,244),(244,248)]⟩,
  ⟨133, [(220,224),(224,228),(240,244),(244,248)]⟩,
  ⟨134, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨135, [(208,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨137, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨140, [(192,194),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨142, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨143, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨144, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨145, [(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨146, [(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨184, [(216,220),(220,224),(224,228)]⟩,
  ⟨185, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨186, [(192,194),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨187, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨189, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨190, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨192, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨193, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨194, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨195, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨196, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨197, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨198, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨199, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨201, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨202, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨203, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨204, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨205, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨206, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨207, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨213, [(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨214, [(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨215, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨216, [(68,70),(70,72),(72,76),(76,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨217, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨218, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272)]⟩,
  ⟨219, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨220, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨223, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨224, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨226, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨230, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨231, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨232, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨234, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨235, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(220,224),(224,228)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨244, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨245, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨246, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨247, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨248, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨249, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨250, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨251, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨252, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 212 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨1, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨2, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨3, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨4, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨5, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨6, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨7, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨8, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨9, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨10, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨11, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨15, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨16, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨18, [(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨19, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨20, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨21, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨23, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨24, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨25, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(208,224),(224,240)]⟩,
  ⟨27, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨28, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(216,224),(224,232)]⟩,
  ⟨29, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(304,308),(308,312),(312,316)]⟩,
  ⟨30, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨31, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨32, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨33, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨34, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨35, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨36, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨37, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨38, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨39, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨40, [(224,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨41, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨42, [(220,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨49, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨50, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨51, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨55, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨59, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨64, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨66, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨69, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨70, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨71, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨72, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨73, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨74, [(200,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨75, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨76, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨77, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨78, [(208,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨79, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨80, [(220,224),(224,228)]⟩,
  ⟨84, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨85, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨86, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨87, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨88, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨89, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨90, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨93, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨98, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨99, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨100, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨101, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨102, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨103, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨104, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨105, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨107, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨108, [(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨119, [(180,182),(182,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨120, [(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨123, [(192,208),(208,224),(224,256),(256,260)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨128, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨129, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨133, [(220,224),(240,244)]⟩,
  ⟨134, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨135, [(208,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨137, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨140, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨142, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨143, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨144, [(192,196),(196,200),(200,208),(208,224),(224,228)]⟩,
  ⟨145, [(194,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨146, [(204,208),(208,212)]⟩,
  ⟨184, [(216,224),(224,232)]⟩,
  ⟨185, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨186, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨187, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨189, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨190, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨192, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨193, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨194, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨195, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨196, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨197, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨198, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨199, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨203, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨204, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨205, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨207, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨213, [(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨214, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨215, [(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨217, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨218, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨219, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨220, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨222, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨223, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260)]⟩,
  ⟨224, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256)]⟩,
  ⟨225, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨226, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨230, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨231, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨232, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨233, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨234, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨235, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(220,224),(224,228)]⟩,
  ⟨236, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨246, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨248, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨249, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨250, [(82,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨251, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨252, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 212 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨1, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨2, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨3, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨4, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨5, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨6, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨7, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨8, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨9, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨10, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨12, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨15, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨16, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨18, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨19, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨20, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨21, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨23, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨24, [(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨25, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(208,224),(224,240),(240,244)]⟩,
  ⟨27, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨28, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(216,224),(224,232)]⟩,
  ⟨29, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨30, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨31, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨32, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨33, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨34, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨35, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(252,256),(256,264),(264,272),(272,280),(280,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨36, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨37, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨38, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨39, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨40, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨41, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨42, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(220,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨52, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨53, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨60, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨61, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨62, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨64, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨69, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨70, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨71, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨72, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨73, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨74, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨75, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨76, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨77, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨78, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨79, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨80, [(220,224),(224,228)]⟩,
  ⟨86, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨87, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨88, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨89, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨90, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨91, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨92, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨93, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨94, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨95, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨96, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨97, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨98, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨99, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨100, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨101, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨102, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨103, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨104, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨105, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨106, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨107, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨112, [(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨115, [(172,174),(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨120, [(184,188),(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,256),(256,260)]⟩,
  ⟨123, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨125, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨126, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨128, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨129, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨133, [(220,224)]⟩,
  ⟨134, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨135, [(208,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨140, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨142, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨143, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨144, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨145, [(194,196),(196,200),(200,204),(204,208),(208,216),(216,220)]⟩,
  ⟨184, [(216,224),(224,232)]⟩,
  ⟨185, [(200,202),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨186, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨187, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨189, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨190, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨192, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨193, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨194, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨195, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨196, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨197, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨198, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨199, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨204, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨206, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨207, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨208, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨209, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨210, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨211, [(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨212, [(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨213, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨214, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨217, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272)]⟩,
  ⟨218, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨219, [(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨222, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,264)]⟩,
  ⟨223, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260)]⟩,
  ⟨224, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256)]⟩,
  ⟨225, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨230, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨231, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨232, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨233, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨234, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨235, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(220,224),(224,228)]⟩,
  ⟨236, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨237, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194),(194,196),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨238, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨241, [(60,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨245, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨247, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨248, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨249, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨250, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨251, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨252, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 212 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨1, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨2, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨3, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨4, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨5, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨7, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨8, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨10, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨11, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨12, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨13, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨14, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨15, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨16, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨17, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨18, [(190,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨19, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨20, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨21, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨22, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨23, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨24, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨25, [(208,224),(224,240)]⟩,
  ⟨26, [(130,132),(132,134),(134,136),(136,138),(138,140),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨27, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(216,224),(224,232)]⟩,
  ⟨28, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(220,224),(224,228),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨29, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨30, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨31, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨32, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨33, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨34, [(142,144),(144,146),(146,148),(148,150),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨35, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨36, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨37, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨38, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨39, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨40, [(220,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨41, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨43, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨44, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨45, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨46, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨48, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨58, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨60, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨61, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨64, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨65, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨66, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨68, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨69, [(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨70, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨71, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨72, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨73, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨74, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨75, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨76, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨77, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨79, [(220,224),(224,228),(228,232)]⟩,
  ⟨82, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨83, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨84, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨85, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨86, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨87, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨88, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨89, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨90, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨91, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨92, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨108, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨118, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨119, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨120, [(184,188),(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨121, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨123, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨126, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨127, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨128, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨129, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨130, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨132, [(240,244),(244,248)]⟩,
  ⟨133, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨134, [(208,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨136, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨143, [(196,198),(198,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨144, [(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨183, [(220,224),(224,228)]⟩,
  ⟨184, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨185, [(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨186, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨187, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨189, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨190, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨192, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨193, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨194, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨195, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨196, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨197, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨198, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨199, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨200, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨201, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨202, [(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨203, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨204, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨205, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨207, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨213, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨214, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨215, [(68,70),(70,72),(72,76),(76,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨217, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272)]⟩,
  ⟨218, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨219, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨222, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260)]⟩,
  ⟨223, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨224, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨225, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨229, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨230, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨232, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨233, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨234, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(216,224),(224,232),(232,236)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨240, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨241, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨242, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨243, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨244, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨245, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨246, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨247, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨248, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨249, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨250, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨251, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨252, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 220 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨1, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨2, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨3, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨4, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨5, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨7, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨8, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨10, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨11, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨13, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨14, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨15, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨16, [(184,186),(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨17, [(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨18, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨19, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨20, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨21, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨22, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨23, [(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨24, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨25, [(204,206),(206,208),(208,224),(224,240)]⟩,
  ⟨26, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨27, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨28, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(218,220),(220,224),(224,228),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨29, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨30, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨31, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨32, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨33, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨34, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨35, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨36, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨37, [(142,144),(144,146),(146,148),(148,150),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨38, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨39, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨40, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨41, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨43, [(208,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨44, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨45, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨46, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨47, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨48, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨49, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨50, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨51, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨59, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨61, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨64, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨65, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨66, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨68, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨69, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨70, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨71, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨72, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨73, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨74, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨75, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨76, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨77, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨79, [(216,218),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨83, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨84, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨85, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨86, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨87, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨88, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨89, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨90, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨91, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨92, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨98, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨100, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨102, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨104, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨107, [(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨108, [(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(172,174),(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨121, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,256),(256,260)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨126, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨127, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨128, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨129, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨130, [(224,228),(236,240),(240,244)]⟩,
  ⟨132, [(240,244)]⟩,
  ⟨133, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨134, [(206,208),(208,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨136, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,228)]⟩,
  ⟨143, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨144, [(202,204),(204,206),(206,208),(208,212),(212,214),(214,216),(216,218)]⟩,
  ⟨183, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨184, [(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨185, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨186, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨187, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨189, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨190, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨192, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨193, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨194, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨195, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨196, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨197, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨198, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨199, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨201, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨202, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨203, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨204, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨205, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨206, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨207, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨212, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨213, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨214, [(68,70),(70,72),(72,76),(76,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨217, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨218, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨219, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨221, [(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨222, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260)]⟩,
  ⟨223, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256)]⟩,
  ⟨224, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨225, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨229, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨230, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨232, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(222,224)]⟩,
  ⟨235, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(216,224),(224,232),(232,236)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194),(194,196),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨241, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨242, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨243, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨244, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨245, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨246, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨247, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨248, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨249, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨250, [(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨251, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨252, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 220 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨1, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨2, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨3, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨4, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨5, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨7, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨8, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨10, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨11, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨13, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨15, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨16, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨18, [(188,192),(192,256),(256,260)]⟩,
  ⟨19, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨20, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨21, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨22, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨23, [(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨24, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨25, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(204,206),(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨27, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨28, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(220,224),(224,228),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨29, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨30, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨31, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨32, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨33, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨34, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨35, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨36, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨37, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨38, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨39, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨40, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(220,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨41, [(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨43, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨44, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨45, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨46, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨47, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨48, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨49, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360)]⟩,
  ⟨50, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨51, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨52, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨53, [(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨56, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨64, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨65, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨66, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨69, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨70, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨71, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨72, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨73, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨74, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨75, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨76, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨77, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨79, [(216,224),(224,232)]⟩,
  ⟨85, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨86, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨87, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨88, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨89, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨90, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨91, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨93, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224)]⟩,
  ⟨94, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨95, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨96, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨97, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨98, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨100, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨101, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨102, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨103, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨104, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨105, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨106, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨107, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨112, [(168,172),(172,176),(176,192),(192,224),(224,256)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,224),(224,256)]⟩,
  ⟨114, [(172,176),(176,192),(192,224),(224,256)]⟩,
  ⟨115, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨118, [(180,182),(182,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨119, [(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨121, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨122, [(192,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨124, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨126, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨127, [(206,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨128, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨129, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨130, [(224,228)]⟩,
  ⟨133, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨134, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨136, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨143, [(198,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨144, [(204,206),(206,208)]⟩,
  ⟨183, [(220,224),(224,228)]⟩,
  ⟨184, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨185, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨186, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨187, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨188, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨189, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨190, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨192, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨193, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨194, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨195, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨196, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨197, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨198, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨199, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨201, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨203, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨204, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨205, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨207, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨208, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨209, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨210, [(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨211, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨212, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨213, [(68,70),(70,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨214, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272)]⟩,
  ⟨217, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨218, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264)]⟩,
  ⟨221, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260),(260,264)]⟩,
  ⟨222, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,260)]⟩,
  ⟨223, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,256)]⟩,
  ⟨224, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨225, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨229, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨230, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨232, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨233, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨234, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨235, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(216,224),(224,232),(232,236)]⟩,
  ⟨236, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(202,204),(204,206),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨244, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨245, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨246, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨247, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨248, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨249, [(82,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨250, [(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨251, [(88,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨252, [(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 220 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((176:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      have A : |α-angle 216| ≤ angle 8 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [ha.1,ha.2]
      have B : |β-angle 168| ≤ angle 8 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [hL0.1,hL0.2]
      have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
        constructor <;> norm_num [S] <;> linarith only [hL1.1,hL1.2]
      exact witness_of_grouped_bands 216 168 8 8 86016 90112 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 216 168 8 8 90112 94208 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 216 168 8 8 94208 98304 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
  · have hR0 : β ∈ Icc ((176:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : α ≤ ((216:ℝ)*(Real.pi/512))
    · have hL1 : α ∈ Icc ((208:ℝ)*(Real.pi/512)) ((216:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut1⟩
      by_cases hcut2 : f ≤ ((90112:ℝ)/65536)
      · have hL2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 212| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have B : |β-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 212 184 4 8 86016 90112 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((94208:ℝ)/65536)
        · have hL3 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 212| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 212 184 4 8 90112 94208 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 212| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 212 184 4 8 94208 98304 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : α ∈ Icc ((216:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,ha.2⟩
      by_cases hcut2 : f ≤ ((90112:ℝ)/65536)
      · have hL2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 220| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have B : |β-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 220 184 4 8 86016 90112 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((94208:ℝ)/65536)
        · have hL3 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 220| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 220 184 4 8 90112 94208 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 220| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 220 184 4 8 94208 98304 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
