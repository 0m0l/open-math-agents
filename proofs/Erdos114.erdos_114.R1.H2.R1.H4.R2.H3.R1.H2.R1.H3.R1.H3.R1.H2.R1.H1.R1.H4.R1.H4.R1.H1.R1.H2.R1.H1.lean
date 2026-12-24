import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
  ⟨0, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨1, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨2, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨3, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨4, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨5, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨6, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨7, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨8, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨9, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨10, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨11, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨12, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨13, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨14, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨15, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨16, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(208,224),(224,240),(240,244)]⟩,
  ⟨17, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(208,212),(212,216),(216,224),(224,240)]⟩,
  ⟨18, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨19, [(216,224),(224,232),(232,236)]⟩,
  ⟨20, [(216,224),(224,232)]⟩,
  ⟨21, [(216,224),(224,232)]⟩,
  ⟨22, [(220,224),(224,228)]⟩,
  ⟨23, [(220,224),(224,228)]⟩,
  ⟨34, [(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨35, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨36, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨37, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨38, [(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨39, [(220,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨40, [(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨41, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨42, [(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨43, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨45, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨46, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨47, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨48, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨49, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨50, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨51, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨52, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨53, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨54, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨55, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨56, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨57, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨58, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨59, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨60, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨61, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨62, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨63, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨64, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨65, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,272),(272,280)]⟩,
  ⟨66, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨67, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨68, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨69, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨70, [(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨71, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨72, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨73, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(208,224),(224,240),(240,248)]⟩,
  ⟨74, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨75, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(220,224),(224,232),(232,236)]⟩,
  ⟨76, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨77, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨78, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨79, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨80, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨81, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨82, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨83, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨84, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨85, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨86, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨87, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨88, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨89, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨90, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨91, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨92, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨93, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨94, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨95, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨96, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨97, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨98, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨99, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨100, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨101, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨102, [(140,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨103, [(142,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨104, [(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨107, [(150,152),(152,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨108, [(152,154),(154,156),(156,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨109, [(156,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨110, [(158,160),(160,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨115, [(174,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨116, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨117, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨118, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨119, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨120, [(190,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨121, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨123, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨124, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨125, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨126, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨127, [(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨128, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨129, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨130, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨132, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨133, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨134, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨135, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨143, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨144, [(196,198),(198,200),(200,208),(208,224),(224,240)]⟩,
  ⟨145, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨146, [(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨181, [(220,224),(224,228)]⟩,
  ⟨182, [(212,216),(216,224),(224,228)]⟩,
  ⟨183, [(208,216),(216,224),(224,232)]⟩,
  ⟨184, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨185, [(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨186, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(272,276),(276,280),(280,284)]⟩,
  ⟨187, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨188, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨189, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨190, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨191, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨192, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨193, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨194, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨195, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨196, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨197, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨198, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨199, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨200, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨201, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨202, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨203, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨204, [(120,124),(124,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨205, [(118,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨206, [(114,116),(116,120),(120,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨207, [(112,116),(116,120),(120,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨208, [(110,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨209, [(108,112),(112,120),(120,128),(128,192),(192,256),(256,288)]⟩,
  ⟨210, [(106,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨211, [(104,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(102,104),(104,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨213, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨214, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨215, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨217, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨218, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨221, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨222, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨223, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨225, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨226, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨228, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨229, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨230, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨231, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨232, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(220,224),(224,228)]⟩,
  ⟨233, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨234, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨235, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨236, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨237, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨238, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨239, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨240, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨242, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨243, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨244, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨245, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨246, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨247, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨248, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨249, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨250, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨251, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨252, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨253, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨254, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨255, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 248 144 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨1, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨2, [(134,135),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨3, [(134,135),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨4, [(133,134),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨5, [(133,134),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨6, [(133,134),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨7, [(133,134),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨8, [(133,134),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨9, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨10, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨11, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨12, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨13, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨14, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨15, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨16, [(146,148),(148,150),(150,152),(152,154),(154,156),(204,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨17, [(208,224),(224,240),(240,244)]⟩,
  ⟨18, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨19, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨20, [(212,214),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨21, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨22, [(216,224),(224,232)]⟩,
  ⟨23, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨24, [(220,224),(224,228)]⟩,
  ⟨33, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨34, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨35, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨36, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨37, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨38, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨39, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨40, [(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨41, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨42, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨43, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨44, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨46, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨47, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨48, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨49, [(190,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨50, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨51, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨52, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨53, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨54, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨55, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨56, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨57, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨58, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨59, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨60, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨61, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨62, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨63, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨64, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨65, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨66, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨67, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨68, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨69, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨70, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨71, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨72, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨73, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨74, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨75, [(133,134),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(218,220),(220,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨76, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(222,224),(224,226),(226,228)]⟩,
  ⟨77, [(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨78, [(129,130),(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨79, [(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨80, [(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨81, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨82, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨83, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨84, [(125,126),(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨85, [(125,126),(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨86, [(125,126),(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨87, [(125,126),(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨88, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨89, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨90, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨91, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨92, [(128,129),(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨93, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨94, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨95, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨96, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨97, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨98, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨99, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨100, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨101, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨102, [(140,142),(142,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨103, [(142,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨104, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨106, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨108, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨109, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨110, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨115, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨117, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨118, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨119, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨120, [(190,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨121, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨123, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨124, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨125, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨126, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨127, [(222,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨128, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨129, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨130, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨132, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨133, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨135, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨143, [(198,200),(200,208),(208,224),(224,240)]⟩,
  ⟨144, [(200,204),(204,208),(208,224),(224,232),(232,234)]⟩,
  ⟨145, [(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨181, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨182, [(210,212),(212,216),(216,224),(224,228),(228,230),(230,232)]⟩,
  ⟨183, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨184, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨185, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨186, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨187, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨188, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨189, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨190, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨191, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨192, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨193, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨194, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨195, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨196, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨197, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨198, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨199, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨200, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨201, [(125,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨202, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨203, [(118,119),(119,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨204, [(115,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298)]⟩,
  ⟨205, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,294),(294,296)]⟩,
  ⟨206, [(109,110),(110,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,292),(292,294)]⟩,
  ⟨207, [(106,107),(107,108),(108,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨208, [(104,105),(105,106),(106,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨209, [(102,103),(103,104),(104,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨210, [(100,101),(101,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨211, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨213, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨214, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨215, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(90,91),(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨217, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨220, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨221, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨222, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨223, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨225, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨226, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨227, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨228, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨229, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨230, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨231, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨232, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(220,224),(224,228),(228,230)]⟩,
  ⟨233, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨234, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨235, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨236, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨237, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨238, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨239, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨240, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨241, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨242, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨243, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨244, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨245, [(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨246, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨247, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨248, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨249, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨250, [(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨251, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨252, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨253, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨254, [(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨255, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 248 144 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨1, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨2, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨3, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨4, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨5, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨6, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨7, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨8, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨9, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨10, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨11, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨12, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(184,188),(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨13, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨14, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨15, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨16, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨17, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨18, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(208,224),(224,240),(240,244)]⟩,
  ⟨19, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨20, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨21, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(216,224),(224,232),(232,236)]⟩,
  ⟨22, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(216,224),(224,232),(232,236)]⟩,
  ⟨23, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(216,224),(224,228),(228,232)]⟩,
  ⟨24, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(220,224),(224,228)]⟩,
  ⟨25, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166)]⟩,
  ⟨26, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168)]⟩,
  ⟨27, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨28, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨29, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168)]⟩,
  ⟨30, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨31, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨33, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨34, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨35, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨36, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨37, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨38, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨39, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨40, [(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨41, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨43, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨44, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨45, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨46, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨47, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨48, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨49, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨50, [(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨52, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨53, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨54, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨55, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨56, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨57, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨58, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨59, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨60, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨61, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨62, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨63, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨64, [(162,164),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨65, [(160,162),(162,164),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨66, [(158,160),(160,162),(162,164),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨67, [(156,158),(158,160),(160,162),(162,164),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨68, [(154,156),(156,158),(158,160),(160,162),(162,164),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276)]⟩,
  ⟨69, [(154,156),(156,158),(158,160),(160,162),(162,164),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨70, [(154,156),(156,158),(158,160),(160,162),(162,164),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨71, [(154,156),(156,158),(158,160),(160,162),(162,164),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨72, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨73, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨74, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨75, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(220,224),(224,232),(232,236)]⟩,
  ⟨76, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(224,228)]⟩,
  ⟨77, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨78, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨79, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨80, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨81, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨82, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨83, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨84, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨85, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨86, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨87, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨88, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨89, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨90, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨91, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨92, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨93, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨94, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨95, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨96, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨97, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨98, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨99, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨100, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨101, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨102, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨103, [(142,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨104, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨107, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨108, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨109, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨110, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨114, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨116, [(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨117, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨118, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨119, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨120, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨121, [(192,224),(224,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨123, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨124, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨125, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨126, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨127, [(220,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨128, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨129, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨130, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨133, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨134, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨135, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨138, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨139, [(192,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨140, [(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨141, [(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨142, [(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨143, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨144, [(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨145, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨146, [(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨147, [(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨181, [(220,224),(224,228)]⟩,
  ⟨182, [(212,216),(216,224),(224,232)]⟩,
  ⟨183, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨184, [(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨185, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨186, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨187, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨189, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨190, [(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨191, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨192, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨193, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨194, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨195, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨196, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨197, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨198, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨199, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨200, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨201, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨202, [(118,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨203, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨204, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨205, [(108,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨206, [(104,106),(106,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨207, [(102,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨208, [(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨214, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨217, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨220, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨222, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨223, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨225, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨227, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨228, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨229, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨230, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨232, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(220,224),(224,228)]⟩,
  ⟨233, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨234, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨235, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨236, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨237, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨238, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨239, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨240, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨241, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨242, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨243, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨244, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨245, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨246, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨247, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨248, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨249, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨250, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨251, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨252, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨253, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨254, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨255, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 248 136 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨1, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨2, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨3, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨4, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨5, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨6, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨7, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨8, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨9, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨10, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨11, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨12, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨13, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨14, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨15, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨16, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨17, [(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨18, [(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨19, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨20, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨21, [(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨22, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨23, [(216,224),(224,228),(228,232)]⟩,
  ⟨24, [(220,224),(224,228)]⟩,
  ⟨30, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨31, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨32, [(246,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨33, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨35, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨36, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨37, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨38, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨39, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨40, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨41, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨42, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨43, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨44, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨45, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨46, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨47, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨48, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨49, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨50, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨51, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨52, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨53, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨54, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨55, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨56, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨57, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨58, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨59, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨60, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨61, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨62, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨63, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨64, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨65, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨66, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨67, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨68, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨69, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨70, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨71, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨72, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨73, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨74, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨75, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨76, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(222,224),(224,228),(228,230)]⟩,
  ⟨77, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨78, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨79, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨80, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨81, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨82, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨83, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨84, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨85, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨86, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨87, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨88, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨89, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨90, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨91, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨92, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨93, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨94, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨95, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨96, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨97, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨98, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨99, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨100, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨101, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨102, [(142,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨103, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨106, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨108, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨109, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨110, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨116, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨118, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨119, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨120, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨121, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨123, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨124, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨125, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨126, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨127, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨128, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274)]⟩,
  ⟨129, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨130, [(216,218),(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨133, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨135, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨143, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,234)]⟩,
  ⟨144, [(202,204),(204,208),(208,216),(216,224),(224,226)]⟩,
  ⟨181, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨182, [(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨183, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨184, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨185, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨186, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨187, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨188, [(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨189, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨190, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨191, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨192, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨193, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨194, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨195, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨196, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨197, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨198, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨199, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨200, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨201, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨202, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨203, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨204, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨205, [(106,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨206, [(104,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨207, [(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨208, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288)]⟩,
  ⟨209, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨210, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨214, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨216, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨217, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨218, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨220, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨221, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨222, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨223, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨225, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨229, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨230, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨232, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨233, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(212,214),(214,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨234, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨235, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨236, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨237, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨238, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨239, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨240, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨241, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨242, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨243, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨244, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨245, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨246, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨247, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨248, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨249, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨250, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨251, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨252, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨253, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨254, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨255, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 248 152 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨1, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨2, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨3, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨4, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨5, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨6, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨7, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨8, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨9, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨10, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨11, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨12, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(184,186),(186,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨13, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨14, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨15, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨16, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨17, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨18, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(206,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨19, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨20, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨21, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨22, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨23, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(216,224),(224,232),(232,234)]⟩,
  ⟨24, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨25, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨26, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨27, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨28, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨29, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨30, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨31, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(278,280),(280,282)]⟩,
  ⟨32, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨33, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨34, [(156,158),(158,160),(160,162),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨35, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨36, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨37, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨38, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨39, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨40, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨41, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨43, [(208,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨44, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨45, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨46, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨47, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨48, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨50, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨51, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨52, [(188,190),(190,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨53, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨55, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨56, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨57, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨58, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨59, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨60, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨61, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨62, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨63, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨64, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨65, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨66, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨67, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨68, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨69, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨70, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨71, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨72, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨73, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨74, [(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨75, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨76, [(220,224),(224,228),(228,230)]⟩,
  ⟨77, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨78, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨79, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨80, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨81, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨82, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨83, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨84, [(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨85, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨86, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨87, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨88, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨89, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨90, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨91, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨92, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨93, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨94, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨95, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨96, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨97, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨98, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨99, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨100, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨101, [(142,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨102, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨103, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨106, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨108, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨110, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨116, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨118, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨119, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨120, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨121, [(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨123, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282)]⟩,
  ⟨124, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨125, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨126, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨127, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨128, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨129, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨132, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨133, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨134, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨137, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262)]⟩,
  ⟨138, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨139, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨140, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨141, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨142, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨143, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨144, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨145, [(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨146, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,224)]⟩,
  ⟨181, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨182, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨183, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨184, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨185, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨186, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨187, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨190, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨192, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨193, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨194, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,270)]⟩,
  ⟨195, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨196, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨197, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨198, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨199, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨200, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨201, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨202, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨203, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨204, [(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨205, [(104,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨206, [(100,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨211, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨212, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨213, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨214, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274)]⟩,
  ⟨216, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨217, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨219, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨220, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨222, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨223, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨225, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨227, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨228, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨229, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨233, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(214,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨234, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨235, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨236, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨237, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨238, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨239, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨240, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨241, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨243, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨244, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨245, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨246, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨247, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨248, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨249, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨250, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨251, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨252, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨253, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨254, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨255, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 248 136 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨1, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨2, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨3, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨4, [(125,126),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨5, [(125,126),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨6, [(124,125),(125,126),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨7, [(124,125),(125,126),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨8, [(124,125),(125,126),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨9, [(125,126),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨10, [(124,125),(125,126),(178,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨11, [(121,122),(122,123),(123,124),(124,125),(125,126),(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨12, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(186,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨13, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(128,130),(130,132),(132,134),(134,136),(136,138),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨14, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨15, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨16, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨17, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨18, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨19, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨20, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(208,216),(216,224),(224,240),(240,242),(242,244)]⟩,
  ⟨21, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨22, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨23, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨24, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨25, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨26, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174)]⟩,
  ⟨27, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨28, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨29, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨30, [(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨31, [(124,125),(125,126),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨32, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨33, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨34, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨35, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨36, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334)]⟩,
  ⟨37, [(154,156),(156,158),(158,160),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨38, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨39, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨40, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨41, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨43, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨44, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨45, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨47, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨52, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨53, [(192,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨54, [(190,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨55, [(190,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨56, [(188,190),(190,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨57, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨58, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨59, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨60, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨61, [(188,190),(190,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨62, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨63, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨64, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨65, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨66, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨68, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨69, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨70, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨71, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨72, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨73, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨74, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨75, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨76, [(220,224),(224,228),(228,230)]⟩,
  ⟨79, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨80, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨81, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨82, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨83, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨84, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨85, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨86, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨87, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨88, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨89, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨90, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨91, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨92, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨93, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨94, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨96, [(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨97, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨98, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨99, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨100, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨102, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨104, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨105, [(150,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨106, [(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨107, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨109, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨110, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨112, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨116, [(176,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨118, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨119, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨120, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨121, [(192,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨123, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨124, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨125, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨126, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨127, [(222,224),(224,228),(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨128, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨129, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨132, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨133, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨134, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨137, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨138, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨139, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨140, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨142, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨143, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨144, [(196,198),(198,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨145, [(202,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨181, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨182, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨183, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨184, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨185, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨186, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨187, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨188, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨190, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨191, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨192, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨193, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨194, [(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨195, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨196, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨197, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨198, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨199, [(119,120),(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨200, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨201, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨202, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨203, [(105,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨204, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨205, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨206, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨207, [(92,93),(93,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨208, [(90,91),(91,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨209, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨210, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨211, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨212, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨213, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨214, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274)]⟩,
  ⟨215, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨218, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨219, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨220, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨221, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨222, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨226, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨227, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨228, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨229, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨230, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨231, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨232, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨233, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨234, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨235, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨236, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨237, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨238, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨239, [(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨240, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨241, [(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨243, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨244, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨245, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨246, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨247, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨248, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨249, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨250, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨251, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨252, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨253, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨254, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨255, [(122,123),(123,124),(124,125),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 248 136 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨1, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨2, [(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨3, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨4, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨5, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨6, [(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨7, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨8, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨9, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨10, [(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨11, [(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨12, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,261)]⟩,
  ⟨13, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨14, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨15, [(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨16, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨17, [(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨18, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨19, [(207,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨20, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,241)]⟩,
  ⟨21, [(211,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨22, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(213,214),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨23, [(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(215,216),(216,224),(224,232),(232,233),(233,234)]⟩,
  ⟨24, [(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨25, [(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160)]⟩,
  ⟨26, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164)]⟩,
  ⟨27, [(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162)]⟩,
  ⟨28, [(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨29, [(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨30, [(261,262),(262,263),(263,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨31, [(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨32, [(246,247),(247,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨33, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨34, [(234,235),(235,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨35, [(229,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨36, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334)]⟩,
  ⟨37, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨38, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨39, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨40, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨41, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨42, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨43, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨44, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨45, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨46, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨47, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨48, [(189,190),(190,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨49, [(187,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨50, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨51, [(183,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨52, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨53, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨54, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨55, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨56, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨57, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨58, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨59, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨60, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨61, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨62, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨63, [(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨64, [(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨65, [(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨66, [(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨67, [(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨68, [(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨69, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨70, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,273)]⟩,
  ⟨71, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨72, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨73, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨74, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,251)]⟩,
  ⟨75, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(215,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243)]⟩,
  ⟨76, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨77, [(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178)]⟩,
  ⟨78, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186)]⟩,
  ⟨79, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,191),(191,192),(192,193),(193,194)]⟩,
  ⟨80, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,203),(203,204),(204,205)]⟩,
  ⟨81, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,215)]⟩,
  ⟨82, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨83, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨84, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨85, [(129,130),(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨86, [(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨87, [(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨88, [(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨89, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨90, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨91, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨92, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨93, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨94, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨95, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨96, [(135,136),(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨97, [(136,137),(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨98, [(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨99, [(138,139),(139,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨100, [(140,142),(142,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨101, [(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨102, [(143,144),(144,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨103, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨105, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨106, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨107, [(152,153),(153,154),(154,156),(156,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨108, [(155,156),(156,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨109, [(157,158),(158,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨110, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨112, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨113, [(167,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨115, [(173,174),(174,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨117, [(179,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨118, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨119, [(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨120, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨121, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨122, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨123, [(199,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨124, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨125, [(207,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨126, [(213,214),(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨127, [(221,222),(222,224),(224,228),(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨128, [(231,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨129, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨130, [(216,218),(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨131, [(211,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,269),(269,270),(270,271),(271,272)]⟩,
  ⟨132, [(207,208),(208,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨133, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨134, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨135, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260)]⟩,
  ⟨136, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨137, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨138, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨139, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨140, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨141, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨142, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,233)]⟩,
  ⟨143, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,226)]⟩,
  ⟨181, [(213,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨182, [(204,205),(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨183, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨184, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨185, [(186,187),(187,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨186, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨187, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨188, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250)]⟩,
  ⟨189, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨190, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨191, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨192, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(266,267),(267,268),(268,269),(269,270)]⟩,
  ⟨193, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨194, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨195, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨196, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨197, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨198, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨199, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨200, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294)]⟩,
  ⟨201, [(114,115),(115,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨202, [(111,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨203, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨204, [(104,105),(105,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨205, [(101,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,290),(290,292)]⟩,
  ⟨206, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨207, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨208, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨209, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨210, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨212, [(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨213, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨214, [(82,83),(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274)]⟩,
  ⟨216, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨217, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨219, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨220, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨221, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨222, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨223, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨224, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨225, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨227, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨228, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨229, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨230, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,207),(207,208)]⟩,
  ⟨231, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204)]⟩,
  ⟨232, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,203),(203,204),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨233, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,203),(203,204),(213,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨234, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨235, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨236, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨237, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,261),(261,262)]⟩,
  ⟨238, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨239, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨240, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨241, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨242, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨243, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨244, [(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨245, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨246, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨247, [(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨248, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨249, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨250, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨251, [(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨252, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨253, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨254, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨255, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 248 152 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨1, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨2, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨3, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨4, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨5, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨6, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨7, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨8, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨9, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨10, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨11, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨12, [(130,132),(132,134),(134,136),(136,138),(138,140),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨13, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨14, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨15, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨16, [(130,132),(132,134),(134,136),(136,138),(138,140),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨17, [(132,134),(134,136),(136,138),(138,140),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨18, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨19, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨20, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(208,224),(224,240),(240,242)]⟩,
  ⟨21, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨22, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨23, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨24, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨25, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨26, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨27, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨28, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(274,276),(276,278),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨29, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨30, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨31, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨32, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨33, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨34, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨35, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨36, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨37, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨38, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨39, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨40, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨41, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨44, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨45, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨46, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨47, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨48, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨49, [(190,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨50, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨51, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨52, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨53, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨54, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨55, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨56, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨58, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨59, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨60, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨61, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨62, [(178,180),(180,182),(182,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨63, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨64, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨65, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨66, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨67, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨68, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨69, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨70, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨71, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨72, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨73, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨74, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨75, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨76, [(220,224),(224,228),(228,230)]⟩,
  ⟨77, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨78, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨79, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨80, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨81, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨82, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨83, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨84, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨85, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨86, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨87, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨88, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨89, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨90, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨91, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨92, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨93, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨94, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨95, [(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨96, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨97, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨98, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨99, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨100, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨101, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨102, [(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨105, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨106, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨107, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨109, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨110, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨115, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨117, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨118, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨119, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨120, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨121, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨123, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨124, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨125, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨126, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨127, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨128, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨129, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨130, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨132, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨133, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨135, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨137, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨141, [(198,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨142, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨143, [(204,206),(206,208),(208,212),(212,216),(216,220)]⟩,
  ⟨181, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨182, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨183, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨184, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨185, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨186, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨187, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨188, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨189, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨190, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨191, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨192, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨193, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨194, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨195, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨196, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨197, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨198, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨199, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨200, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨201, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨202, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨203, [(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨204, [(100,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨205, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨206, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(88,90),(90,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨211, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨212, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨213, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨214, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274)]⟩,
  ⟨216, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨223, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨226, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨227, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨228, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨233, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨234, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(204,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨235, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨236, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨237, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨238, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨239, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨240, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨241, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨243, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨244, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨245, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨246, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨247, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨248, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨249, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨250, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨251, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨252, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨253, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨254, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨255, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 248 152 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨1, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨2, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨3, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨4, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨5, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨6, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨7, [(138,140),(140,142),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨8, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨9, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨10, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨11, [(186,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨12, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨13, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨14, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨15, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨16, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨17, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨18, [(130,132),(132,134),(134,136),(136,138),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨19, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨20, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(206,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨21, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨22, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨23, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨24, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨25, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨26, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨27, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨28, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨29, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨30, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨31, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨32, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨33, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨34, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨35, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨36, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨37, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨38, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨40, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(208,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨44, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨45, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨46, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨47, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨48, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨49, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨50, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨52, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨53, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨54, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨56, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨57, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨58, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨59, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨60, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨61, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨62, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨63, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨64, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨65, [(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨66, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨67, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨68, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨69, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨70, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨71, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨72, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨73, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨74, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨75, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨76, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨78, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨79, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨80, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨81, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨82, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨83, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨84, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨85, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨86, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨87, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨88, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨89, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨90, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨91, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨92, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨93, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨94, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨96, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨97, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨98, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨99, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨100, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨101, [(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨104, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨105, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨106, [(152,156),(156,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨107, [(154,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨110, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨114, [(172,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨115, [(174,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨117, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨118, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨119, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨120, [(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨121, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨123, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨124, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨125, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨126, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨127, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨128, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨129, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨130, [(216,218),(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨132, [(208,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨133, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨135, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨138, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨140, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨141, [(198,200),(200,204),(204,208),(208,224),(224,232)]⟩,
  ⟨142, [(202,204),(204,208),(208,216),(216,224),(224,226)]⟩,
  ⟨181, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨182, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨183, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨184, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨185, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨186, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨187, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨188, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨189, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨190, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨191, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨192, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨193, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨194, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨195, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨196, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨197, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨198, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨199, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨200, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨201, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨202, [(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨203, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨204, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨205, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨206, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨207, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨208, [(88,90),(90,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨209, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨210, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨211, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨212, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨213, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨214, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274)]⟩,
  ⟨215, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨216, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨219, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨220, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨221, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨226, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨227, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨228, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨229, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨230, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨231, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨232, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨233, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(206,208),(208,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨235, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨236, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨237, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨238, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨239, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨240, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨241, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨243, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨244, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨245, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨246, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨247, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨248, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨249, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨250, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨251, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨252, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨253, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨254, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨255, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 248 152 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : f ≤ ((57344:ℝ)/65536)
  · have hL0 : f ∈ Icc ((32768:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hf.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 144| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 248 144 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 144| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 248 144 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : β ≤ ((144:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((128:ℝ)*(Real.pi/512)) ((144:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut2⟩
        have A : |α-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 136| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 248 136 8 8 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : β ∈ Icc ((144:ℝ)*(Real.pi/512)) ((160:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hb.2⟩
        have A : |α-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 248 152 8 8 49152 57344 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : f ∈ Icc ((57344:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut0).le,hf.2⟩
    by_cases hcut1 : β ≤ ((144:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((128:ℝ)*(Real.pi/512)) ((144:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : f ≤ ((65536:ℝ)/65536)
      · have hL2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 136| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 248 136 8 8 57344 65536 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have A : |α-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 136| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 248 136 8 8 65536 73728 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : β ∈ Icc ((144:ℝ)*(Real.pi/512)) ((160:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : f ≤ ((65536:ℝ)/65536)
      · have hL2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 248 152 8 8 57344 65536 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : f ≤ ((69632:ℝ)/65536)
        · have hL3 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 248| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 248 152 8 8 65536 69632 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 248| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 152| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 248 152 8 8 69632 73728 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
