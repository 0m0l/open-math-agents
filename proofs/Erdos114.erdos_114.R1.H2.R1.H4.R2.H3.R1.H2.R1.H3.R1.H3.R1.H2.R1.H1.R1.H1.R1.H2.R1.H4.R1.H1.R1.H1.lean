import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
  ⟨1, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨6, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨8, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨13, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨14, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨16, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨17, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨18, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨19, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨20, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨21, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨22, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨23, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨24, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨25, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨26, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨27, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨28, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨29, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨30, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨31, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨32, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨33, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨34, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨35, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨36, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨37, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨38, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨39, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨40, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨41, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨44, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨45, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨46, [(206,208),(208,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨47, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨61, [(282,284),(284,286),(286,288)]⟩,
  ⟨62, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨63, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨64, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨65, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨66, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨67, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨68, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨69, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨70, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨71, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨72, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨73, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨74, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨75, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨77, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨78, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨79, [(190,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨80, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨81, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨82, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨83, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨84, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨85, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨86, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨87, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨88, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨89, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨90, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨91, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨93, [(190,192),(192,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨95, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨96, [(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨101, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨102, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨103, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨104, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨105, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨106, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨107, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨108, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨109, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨110, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨112, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨115, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨117, [(166,168),(168,172),(172,176),(176,192),(192,256)]⟩,
  ⟨118, [(168,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨119, [(168,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨120, [(168,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨121, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(172,174),(174,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272)]⟩,
  ⟨127, [(176,192),(192,256),(256,272)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨132, [(188,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨133, [(190,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨134, [(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨135, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨140, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨141, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨142, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨143, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨144, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨145, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨146, [(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨147, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨148, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨155, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨157, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨158, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨159, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨160, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨161, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨163, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨164, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨165, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨166, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨167, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨168, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨169, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨170, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨171, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨172, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨173, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨174, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨175, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨176, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨177, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨178, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨179, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨180, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨181, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨206, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨208, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨212, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨214, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨215, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨216, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨219, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨220, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨221, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨222, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨223, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨224, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨225, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨226, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨228, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨229, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨230, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨233, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨235, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨236, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨237, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨242, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 20 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨1, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨2, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨3, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨4, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨6, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨7, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨8, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390)]⟩,
  ⟨10, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨12, [(167,168),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨13, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨14, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨15, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨16, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨17, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨18, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨19, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨20, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨21, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨22, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨23, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨24, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨25, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨26, [(167,168),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨27, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨28, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨29, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨30, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨31, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨32, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨33, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨34, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨35, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨36, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨37, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨38, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨39, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨40, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨41, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨42, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨44, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨46, [(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨61, [(284,286),(286,288)]⟩,
  ⟨62, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨63, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨64, [(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨65, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨66, [(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨67, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨68, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨69, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨70, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨71, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨72, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨73, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨74, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨75, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨77, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨78, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨79, [(190,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨81, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨82, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨83, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨84, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨85, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨86, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨87, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨88, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨89, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨90, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨91, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨93, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨96, [(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨102, [(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨103, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨104, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨105, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨106, [(167,168),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨107, [(167,168),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(167,168),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨109, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨110, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨111, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨113, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨115, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨117, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨119, [(172,176),(176,192),(192,256)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨121, [(172,174),(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨123, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨124, [(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨125, [(176,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨128, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨129, [(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨131, [(190,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨132, [(190,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨133, [(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨139, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨142, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨143, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨144, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨145, [(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨146, [(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨147, [(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨155, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨157, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨158, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨160, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨161, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨162, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨163, [(156,157),(157,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨164, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨165, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨166, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨167, [(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨168, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨169, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨170, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨171, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨172, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨173, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨174, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨175, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨176, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨177, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨178, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨179, [(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨180, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨181, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨182, [(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨208, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨209, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨212, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨213, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨215, [(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨216, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(131,132),(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨219, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨220, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨222, [(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨224, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨225, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨226, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨227, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨228, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨229, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨230, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨231, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨232, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨233, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨234, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨235, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨236, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨237, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨238, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨239, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨240, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨241, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨242, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 20 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨1, [(199,200),(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨2, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨3, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨4, [(187,188),(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨6, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨7, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨8, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨9, [(173,174),(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨10, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨11, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨12, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨13, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨14, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨15, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨16, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨17, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨18, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨19, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨20, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨21, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨22, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨23, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨24, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨25, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨26, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨27, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨28, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨29, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨30, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨31, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨32, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨33, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨34, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨35, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨36, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨37, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨39, [(186,187),(187,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨40, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨41, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨42, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨43, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨44, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨45, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨46, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,251)]⟩,
  ⟨47, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243),(243,244)]⟩,
  ⟨48, [(217,218),(218,220),(220,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨61, [(286,288),(288,290)]⟩,
  ⟨62, [(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨63, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨64, [(250,251),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨65, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318)]⟩,
  ⟨66, [(238,239),(239,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨67, [(233,234),(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨68, [(228,229),(229,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨70, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨71, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨72, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨73, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨74, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨75, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨76, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨77, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨78, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨79, [(191,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨80, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨81, [(186,187),(187,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨82, [(184,185),(185,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨83, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨84, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨85, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨86, [(179,180),(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨87, [(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨88, [(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨89, [(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨90, [(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨91, [(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨92, [(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨93, [(194,195),(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨95, [(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨96, [(206,207),(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236),(236,237)]⟩,
  ⟨102, [(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196)]⟩,
  ⟨103, [(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207)]⟩,
  ⟨104, [(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨105, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,218),(218,219)]⟩,
  ⟨106, [(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,223)]⟩,
  ⟨107, [(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨108, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨109, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨110, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨111, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨113, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨114, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨115, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨116, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨117, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨118, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨119, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨121, [(176,178),(178,180),(180,184),(184,192),(192,256)]⟩,
  ⟨122, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨123, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨124, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨126, [(181,182),(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨127, [(183,184),(184,192),(192,256),(256,264)]⟩,
  ⟨128, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨129, [(188,192),(192,256),(256,264)]⟩,
  ⟨130, [(191,192),(192,256),(256,264)]⟩,
  ⟨131, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨135, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨136, [(203,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨137, [(205,206),(206,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨138, [(207,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨141, [(215,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨142, [(217,218),(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨144, [(223,224),(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨145, [(227,228),(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨146, [(231,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨147, [(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249),(249,250)]⟩,
  ⟨152, [(212,213),(213,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,229)]⟩,
  ⟨153, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,233),(233,234)]⟩,
  ⟨154, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨155, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨156, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨157, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨158, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨159, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨160, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨161, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨162, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨163, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨164, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨165, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨166, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨167, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨168, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨169, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨170, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨171, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨172, [(139,140),(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨173, [(139,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨174, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨175, [(139,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226),(226,227)]⟩,
  ⟨176, [(139,140),(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨177, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨178, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,213)]⟩,
  ⟨179, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,207)]⟩,
  ⟨180, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201)]⟩,
  ⟨181, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,191),(191,192),(192,193)]⟩,
  ⟨182, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,177),(177,178),(178,179),(179,180),(180,181)]⟩,
  ⟨203, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨205, [(193,194),(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨206, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨207, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨208, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨212, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨213, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨215, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨216, [(135,136),(136,137),(137,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(125,126),(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨219, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨220, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨221, [(111,112),(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨222, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨224, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨225, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨226, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨227, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨229, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨230, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨231, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨232, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨233, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨234, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨235, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨236, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨237, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨238, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨239, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨240, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨241, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨245, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨246, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨251, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨253, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨254, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨255, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 20 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(204,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404),(404,406)]⟩,
  ⟨1, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404),(404,406)]⟩,
  ⟨2, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨3, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨4, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨8, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨10, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390)]⟩,
  ⟨13, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨14, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨16, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨17, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨18, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨19, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨20, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨21, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨22, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨23, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨24, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨25, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨26, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨27, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨28, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨29, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨30, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨31, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨32, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨33, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨34, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨35, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨36, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨37, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨38, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨39, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨40, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨41, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨42, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨43, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨44, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨45, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨46, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨62, [(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨63, [(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨64, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨65, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨66, [(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨67, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨69, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨70, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨71, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨72, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨73, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨74, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨75, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨76, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨79, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨80, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨81, [(188,190),(190,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨82, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨83, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨84, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨85, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨86, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨87, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨88, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨89, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨90, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨91, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨92, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨93, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨94, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨96, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨104, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨105, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨106, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨107, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨108, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨111, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨112, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨113, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨114, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨116, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨122, [(180,184),(184,192),(192,256)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨124, [(180,182),(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨125, [(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨126, [(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨127, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨128, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨129, [(190,192),(192,256),(256,260),(260,262)]⟩,
  ⟨130, [(192,256),(256,260),(260,262)]⟩,
  ⟨131, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨133, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨134, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨135, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨137, [(206,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨138, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨139, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨142, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨143, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨144, [(224,226),(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨145, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258)]⟩,
  ⟨146, [(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨152, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨153, [(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨154, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨155, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨157, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨158, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨159, [(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨160, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨161, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨162, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨163, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨164, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨165, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨166, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨167, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨168, [(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨169, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨170, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨171, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨172, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨173, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨174, [(136,140),(140,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨175, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨176, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨177, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨178, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨179, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨180, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨181, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198)]⟩,
  ⟨182, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨183, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨205, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨206, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨207, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨208, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨210, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨213, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨214, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨215, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨216, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨219, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨220, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨222, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨223, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨224, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨225, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨226, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨227, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨228, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨229, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨232, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨233, [(65,66),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨234, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨235, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨236, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨237, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨238, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨239, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨240, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨241, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨242, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(40,41),(41,42),(42,44),(44,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(40,41),(41,42),(42,44),(44,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 20 260 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404),(404,406)]⟩,
  ⟨1, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨2, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨3, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨4, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨6, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨8, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨10, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨12, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨13, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨14, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨15, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨16, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨17, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨18, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨19, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨20, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨21, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨22, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨23, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨24, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨25, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨26, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨27, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨28, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨29, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨30, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨31, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨32, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨33, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨34, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨35, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨36, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨37, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨38, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨39, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨40, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨41, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨42, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨43, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨44, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨45, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨46, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨47, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨60, [(288,290),(290,292),(292,294)]⟩,
  ⟨61, [(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨62, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨63, [(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨64, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨65, [(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨66, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨67, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨68, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨69, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨70, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨71, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨72, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨73, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨74, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨75, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨77, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨78, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨79, [(190,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨80, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨81, [(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨82, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨83, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨84, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨85, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨86, [(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨87, [(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨88, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨89, [(184,186),(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨90, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨91, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨92, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨93, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨94, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨95, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨96, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨104, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨105, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨106, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨107, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨108, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨110, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨111, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨112, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨113, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨114, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨116, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨122, [(180,184),(184,192),(192,256)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨124, [(182,184),(184,192),(192,256),(256,258)]⟩,
  ⟨125, [(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨126, [(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨127, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨128, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨129, [(192,256),(256,260),(260,262)]⟩,
  ⟨130, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨131, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨132, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨133, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨136, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨137, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨139, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨140, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨141, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨142, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨143, [(224,228),(228,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨144, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨145, [(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨152, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨153, [(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨154, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨155, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨157, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨158, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨159, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨160, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨161, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨162, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨163, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨164, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨165, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨166, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨167, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨168, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨169, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨170, [(139,140),(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨171, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨172, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨173, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨174, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨175, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨176, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨177, [(138,139),(139,140),(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨178, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨179, [(142,143),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨180, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198)]⟩,
  ⟨181, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨182, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨205, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨208, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨210, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨213, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨214, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨215, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨216, [(131,132),(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨218, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨219, [(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨220, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(107,108),(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨222, [(103,104),(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨224, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨225, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨226, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨227, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨228, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨229, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨230, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨231, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨232, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨233, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨234, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨235, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨236, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨237, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨238, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨239, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨240, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨241, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨242, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(40,41),(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 20 268 4 4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨2, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨5, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨6, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨7, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨8, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨9, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨11, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨12, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨13, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨14, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨15, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨16, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨17, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨18, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨19, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨20, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨21, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨22, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨23, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨24, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨25, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨26, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨27, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨28, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨29, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨30, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨31, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨32, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨33, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨34, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨35, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨36, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨37, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨38, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨39, [(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨40, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨41, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨43, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨44, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨46, [(206,208),(208,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨59, [(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨60, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨61, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨62, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨63, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨64, [(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨65, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨66, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨67, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨70, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨71, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨72, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨73, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨74, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨76, [(192,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨77, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨78, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨79, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨80, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨81, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨83, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨84, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨85, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨86, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨87, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨88, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨89, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨90, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨91, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨92, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨93, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨95, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨96, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨100, [(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨101, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨102, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨103, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨104, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨105, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨106, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨107, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨108, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨110, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨115, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨117, [(166,168),(168,172),(172,176),(176,192),(192,256)]⟩,
  ⟨118, [(168,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨119, [(168,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨120, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨127, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨129, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨131, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨132, [(190,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨133, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨139, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨142, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨143, [(218,220),(220,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨144, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨145, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨146, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨147, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨152, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨155, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨157, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨158, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨159, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨160, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨161, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨162, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨163, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨164, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨165, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨166, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨167, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨168, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨169, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨171, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨172, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨173, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨174, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨175, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨176, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨177, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨178, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨179, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨186, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨187, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨188, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨189, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨190, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288)]⟩,
  ⟨191, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨192, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨193, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨194, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨195, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292)]⟩,
  ⟨196, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(288,292)]⟩,
  ⟨197, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨198, [(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨199, [(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨200, [(282,284),(284,286)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨206, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨208, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨212, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨213, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨215, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨216, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨218, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨219, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨220, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨221, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨222, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨223, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨224, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨227, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨228, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨231, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨235, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨236, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 20 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨1, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396)]⟩,
  ⟨2, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨3, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨4, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨5, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨6, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨7, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨8, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨9, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨10, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨11, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨12, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨13, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨14, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨15, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨16, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨17, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨18, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨19, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨20, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨21, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨22, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨23, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨24, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨25, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨26, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨27, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨28, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨29, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨30, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨31, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨32, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨33, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨34, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨35, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨36, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨37, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨38, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨39, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨40, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨41, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨42, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨43, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨44, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨46, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨59, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨60, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨61, [(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨62, [(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨63, [(244,246),(246,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨64, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨65, [(234,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨66, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨67, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨68, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨69, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨70, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨71, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨72, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨73, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨74, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨76, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨77, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨78, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨79, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨80, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨81, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨82, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨83, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨84, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨85, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨86, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨87, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨88, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨89, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨90, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨91, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨92, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨93, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨94, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨95, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨96, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨99, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨101, [(180,182),(182,184),(184,186)]⟩,
  ⟨102, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨103, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨104, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨105, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨106, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨107, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨108, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨109, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨111, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨113, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨115, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨117, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨119, [(172,176),(176,192),(192,256)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨121, [(172,174),(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨123, [(174,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨124, [(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨125, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨128, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨130, [(190,192),(192,256),(256,264),(264,266)]⟩,
  ⟨131, [(192,256),(256,264),(264,266)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨138, [(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨142, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨143, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨144, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨145, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨146, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨155, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨157, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨158, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨159, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨160, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨161, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨163, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨164, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨165, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨166, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨167, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨168, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨169, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨170, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨172, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨173, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨174, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨175, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨176, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨177, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨178, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198)]⟩,
  ⟨179, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨186, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨187, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨188, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨189, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨190, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨191, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨192, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨193, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨194, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨195, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨196, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨197, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨198, [(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨199, [(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨200, [(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨208, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨209, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨211, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨212, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨213, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨215, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨216, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨218, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨219, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨220, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨222, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨223, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨224, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨227, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨228, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨229, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨230, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨232, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨233, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨235, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨240, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨242, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨243, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨252, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 20 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨1, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨2, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨3, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨4, [(188,189),(189,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨5, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨6, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨7, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨8, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨9, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨10, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨11, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨12, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨13, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨14, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨15, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨16, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨17, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨18, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨19, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨20, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨21, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨22, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨23, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨24, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨25, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨26, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨27, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨28, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨29, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨30, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨31, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨32, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨33, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨34, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨35, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨36, [(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨37, [(183,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨38, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨39, [(186,187),(187,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨40, [(187,188),(188,190),(190,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨41, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨42, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨43, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨44, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨45, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨46, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨48, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨59, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨60, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨61, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨62, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨63, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨64, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨65, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨66, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨67, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨68, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨69, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨70, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨71, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨72, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨73, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨74, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨76, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨77, [(191,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨78, [(188,190),(190,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨79, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨80, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨81, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨82, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨83, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨84, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨85, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨86, [(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨87, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨88, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨89, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨90, [(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨91, [(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨92, [(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨93, [(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨94, [(194,195),(195,196),(196,197),(197,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨95, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨96, [(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨97, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨98, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨101, [(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192)]⟩,
  ⟨102, [(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201)]⟩,
  ⟨103, [(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨104, [(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨105, [(169,170),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨106, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨107, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨108, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨109, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨110, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨111, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨113, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨114, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨115, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨116, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨117, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨118, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨119, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨121, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256)]⟩,
  ⟨122, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨123, [(178,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨124, [(179,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨125, [(181,182),(182,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨126, [(183,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨127, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨128, [(187,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨129, [(190,192),(192,256),(256,260),(260,262)]⟩,
  ⟨130, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨131, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨132, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨133, [(199,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨136, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨137, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨138, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨139, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨140, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨142, [(222,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256)]⟩,
  ⟨143, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨144, [(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨152, [(214,216),(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨153, [(202,203),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨154, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨155, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨157, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨158, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨159, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨160, [(166,167),(167,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨161, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨162, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨163, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨164, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨165, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨166, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨167, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨168, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨169, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨170, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨172, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨173, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨174, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨175, [(145,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨176, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨177, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨178, [(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,199),(199,200)]⟩,
  ⟨179, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,191)]⟩,
  ⟨186, [(278,280),(280,282),(282,284)]⟩,
  ⟨187, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨188, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨189, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨190, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨191, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨192, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨193, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨194, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨195, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨196, [(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨197, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨198, [(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨203, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨204, [(201,202),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨206, [(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨210, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨213, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨214, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨215, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨216, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨218, [(123,124),(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨219, [(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨220, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨221, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨222, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨223, [(101,102),(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨224, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨225, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨226, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨227, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨228, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨229, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨230, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨231, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨232, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨233, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨234, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨235, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨236, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨237, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨238, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨239, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨240, [(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨241, [(51,52),(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨242, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨243, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨244, [(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨245, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨246, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨247, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨248, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨252, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨253, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨90112,94208⟩ (sq ⟨90112,94208⟩) (cube ⟨90112,94208⟩) 20 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨1, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402),(402,404)]⟩,
  ⟨2, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,400),(400,402)]⟩,
  ⟨3, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,392),(392,396),(396,398),(398,400),(400,402)]⟩,
  ⟨4, [(188,189),(189,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨5, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398),(398,400)]⟩,
  ⟨6, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,396),(396,398)]⟩,
  ⟨7, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396),(396,398)]⟩,
  ⟨8, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨9, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨10, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨11, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨12, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨13, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨14, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨15, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨16, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨17, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨18, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨19, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨20, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨21, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨22, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨23, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨24, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨25, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨26, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨27, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨28, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨29, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨30, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨31, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨32, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨33, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨34, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨35, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨36, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,297),(297,298)]⟩,
  ⟨37, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293),(293,294)]⟩,
  ⟨38, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289),(289,290)]⟩,
  ⟨39, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨40, [(186,187),(187,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨41, [(188,189),(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨42, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨43, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨44, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨45, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨46, [(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250),(250,251)]⟩,
  ⟨47, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243),(243,244)]⟩,
  ⟨48, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,230),(230,232),(232,233),(233,234)]⟩,
  ⟨59, [(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297),(297,298),(298,299)]⟩,
  ⟨60, [(268,269),(269,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨61, [(259,260),(260,261),(261,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨62, [(252,253),(253,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨63, [(246,247),(247,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨64, [(241,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨65, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨66, [(231,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨67, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨68, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨69, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨70, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨71, [(211,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨72, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨73, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨74, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨75, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨76, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨78, [(190,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨79, [(187,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨80, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨81, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨82, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨83, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨84, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨85, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨86, [(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨87, [(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨88, [(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨89, [(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,299)]⟩,
  ⟨90, [(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295)]⟩,
  ⟨91, [(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨92, [(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨93, [(192,193),(193,194),(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,281)]⟩,
  ⟨94, [(197,198),(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨95, [(201,202),(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨96, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨97, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨98, [(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨99, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236),(236,237)]⟩,
  ⟨102, [(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193)]⟩,
  ⟨103, [(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,199),(199,200),(200,201),(201,202),(202,203),(203,204)]⟩,
  ⟨104, [(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,209),(209,210),(210,211),(211,212)]⟩,
  ⟨105, [(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216),(216,217)]⟩,
  ⟨106, [(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220),(220,221)]⟩,
  ⟨107, [(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨108, [(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨110, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨111, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,233)]⟩,
  ⟨112, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨113, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨114, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨115, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨116, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨117, [(178,179),(179,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨118, [(179,180),(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨120, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨121, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨123, [(183,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨124, [(184,188),(188,192),(192,256)]⟩,
  ⟨125, [(185,186),(186,188),(188,192),(192,256),(256,257)]⟩,
  ⟨126, [(187,188),(188,192),(192,256),(256,258)]⟩,
  ⟨127, [(189,190),(190,192),(192,256),(256,258)]⟩,
  ⟨128, [(192,256),(256,258)]⟩,
  ⟨129, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,258)]⟩,
  ⟨130, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,257)]⟩,
  ⟨131, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨132, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨133, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨134, [(207,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨135, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨136, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨137, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨138, [(217,218),(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨139, [(219,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255)]⟩,
  ⟨140, [(222,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨141, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,251),(251,252),(252,253)]⟩,
  ⟨142, [(229,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,247),(247,248),(248,249),(249,250),(250,251)]⟩,
  ⟨143, [(235,236),(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247)]⟩,
  ⟨152, [(213,214),(214,216),(216,218),(218,220),(220,224),(224,228),(228,229)]⟩,
  ⟨153, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,233),(233,234)]⟩,
  ⟨154, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨155, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨156, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨157, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨158, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨159, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨160, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨161, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨162, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨163, [(156,157),(157,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨164, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨165, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨166, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨167, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨169, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨170, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨171, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨172, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨173, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,225)]⟩,
  ⟨174, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,221)]⟩,
  ⟨175, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217)]⟩,
  ⟨176, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨177, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨178, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,199),(199,200)]⟩,
  ⟨179, [(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,191)]⟩,
  ⟨180, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176)]⟩,
  ⟨184, [(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285)]⟩,
  ⟨185, [(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289)]⟩,
  ⟨186, [(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨187, [(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294)]⟩,
  ⟨188, [(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296)]⟩,
  ⟨189, [(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨190, [(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297),(297,298),(298,299)]⟩,
  ⟨191, [(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,297),(297,298),(298,299)]⟩,
  ⟨192, [(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,299)]⟩,
  ⟨193, [(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,299)]⟩,
  ⟨194, [(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,299)]⟩,
  ⟨195, [(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,299)]⟩,
  ⟨196, [(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299)]⟩,
  ⟨197, [(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299)]⟩,
  ⟨198, [(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨199, [(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨200, [(295,296),(296,297),(297,298)]⟩,
  ⟨203, [(213,214),(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨204, [(201,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨205, [(192,193),(193,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨206, [(184,185),(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨207, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨208, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨209, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨210, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨211, [(155,156),(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨212, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨213, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨214, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨215, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨216, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨217, [(127,128),(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨218, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨219, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨220, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨221, [(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨222, [(103,104),(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282),(282,283)]⟩,
  ⟨223, [(99,100),(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨224, [(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨225, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286),(286,287),(287,288)]⟩,
  ⟨226, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨227, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨228, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨229, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨230, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨231, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨232, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨233, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨234, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨235, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨236, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨237, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨238, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨239, [(52,53),(53,54),(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨240, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨241, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨242, [(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨243, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨244, [(45,46),(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨245, [(44,45),(45,46),(46,48),(48,50),(50,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨246, [(43,44),(44,45),(45,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨247, [(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259),(259,260)]⟩,
  ⟨248, [(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨249, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨250, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨251, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241),(241,242)]⟩,
  ⟨252, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨253, [(41,42),(42,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨254, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨255, [(41,42),(42,43),(43,44),(44,46),(46,48),(48,52),(52,56),(56,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨94208,98304⟩ (sq ⟨94208,98304⟩) (cube ⟨94208,98304⟩) 20 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((272:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((272:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 264 4 8 81920 86016 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 20 264 4 8 86016 90112 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 264 4 8 90112 94208 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((264:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((264:ℝ)*(Real.pi/512)) := ⟨hL0.1,hcut3⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 260| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 20 260 4 4 94208 98304 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
        · have hR3 : β ∈ Icc ((264:ℝ)*(Real.pi/512)) ((272:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have A : |α-angle 20| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 268| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 20 268 4 4 94208 98304 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : β ∈ Icc ((272:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((90112:ℝ)/65536)
    · have hL1 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 280 4 8 81920 86016 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 20 280 4 8 86016 90112 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
    · have hR1 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((94208:ℝ)/65536)
      · have hL2 : f ∈ Icc ((90112:ℝ)/65536) ((94208:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨90112,94208⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 20 280 4 8 90112 94208 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
      · have hR2 : f ∈ Icc ((94208:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 20| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨94208,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 20 280 4 8 94208 98304 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
